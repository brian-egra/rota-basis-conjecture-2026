/-
  RotaMultiDirectSums.lean
  Standalone Lean 4.35.0 formalization (zero external dependencies, zero sorry,
  zero native_decide, standard axioms only) of Multi-Summand Circulant and Direct-Sum Theorems on Rota's Basis Conjecture:

  1. `exists_perm_avoiding_option` & `copaving_unique_dep_ext`
  2. `rota_copaving_circulant_ge_2r` (Ghost-Hall deterministic theorem: ALL r >= 3, ALL m >= 2r, ZERO row relabeling!)
  3. `rota_copaving_circulant_all_m` (Unified ALL r >= 3, ALL m >= r + 1 copaving circulant, ZERO row relabeling!)
  4. `rota_rank1_circulant` & `rota_rank2_circulant` (ALL rank-1 and rank-2 matroids, ALL m >= r, ZERO row relabeling!)
  5. `hasCirculantDecomp_directSumRect` (Universal closure of circulant decompositions under rectangular direct sum!)
  6. `rota_direct_sum_unequal_copaving` (Rota's Basis Conjecture for EVERY C_1 + C_2 of ARBITRARY UNEQUAL RANKS r_1, r_2 >= 1!)
  7. `rota_direct_sum_multi` (Inductive closure over ARBITRARY FINITE MULTI-SUMMAND DIRECT SUMS M_1 + ... + M_k of transversal,
     rank-1, rank-2, and copaving [including ALL sparse paving!] matroids of arbitrary ranks!)
-/

namespace RotaMultiDirectSums

-- ============================================================================
-- SECTION 1: BASIC LIST, CARDINALITY, AND SUBSET COMBINATORICS ON `Fin N`
-- ============================================================================

abbrev Subset (N : Nat) := Fin N → Bool

def subCard {N : Nat} (S : Subset N) : Nat :=
  ((List.finRange N).filter S).length

def isSub {N : Nat} (A B : Subset N) : Prop :=
  ∀ i : Fin N, A i = true → B i = true

def sUnion {N : Nat} (A B : Subset N) : Subset N :=
  fun i => A i || B i

def sInter {N : Nat} (A B : Subset N) : Subset N :=
  fun i => A i && B i

def sCompl {N : Nat} (A : Subset N) : Subset N :=
  fun i => !(A i)

def sInsert {N : Nat} (S : Subset N) (x : Fin N) : Subset N :=
  fun i => if i == x then true else S i

def sErase {N : Nat} (S : Subset N) (x : Fin N) : Subset N :=
  fun i => if i == x then false else S i

def sEmpty (N : Nat) : Subset N := fun _ => false

theorem beq_fin_eq {N : Nat} (a b : Fin N) : (a == b) = true ↔ a = b := by
  cases a; cases b; simp [BEq.beq]

theorem beq_fin_false_of_ne {N : Nat} {a b : Fin N} (h : a ≠ b) : (a == b) = false := by
  cases hb : (a == b)
  · rfl
  · exact absurd ((beq_fin_eq a b).mp hb) h

theorem sInsert_self {N : Nat} (S : Subset N) (x : Fin N) : sInsert S x x = true := by
  simp [sInsert]

theorem sInsert_ne {N : Nat} (S : Subset N) {x i : Fin N} (h : i ≠ x) :
    sInsert S x i = S i := by
  simp [sInsert, beq_fin_false_of_ne h]

theorem sErase_self {N : Nat} (S : Subset N) (x : Fin N) : sErase S x x = false := by
  simp [sErase]

theorem sErase_ne {N : Nat} (S : Subset N) {x i : Fin N} (h : i ≠ x) :
    sErase S x i = S i := by
  simp [sErase, beq_fin_false_of_ne h]

theorem list_filter_compl_add {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !(p x))).length = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> simp [List.filter, hp] <;> omega

theorem list_filter_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have iht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hp : p a
    · cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
    · have hq : q a = true := h a (List.mem_cons_self ..) hp
      simp [List.filter, hp, hq]; omega

theorem list_filter_strict_mono {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = true → q x = true)
    (x₀ : α) (hx₀ : x₀ ∈ l) (hp0 : p x₀ = false) (hq0 : q x₀ = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hx₀
  | cons a t ih =>
    cases List.mem_cons.mp hx₀ with
    | inl heq =>
      subst heq
      have hle := list_filter_mono t p q (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [List.filter, hp0, hq0]; omega
    | inr hmem =>
      have iht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hmem
      cases hp : p a
      · cases hq : q a <;> simp [List.filter, hp, hq] <;> omega
      · have hq : q a = true := h a (List.mem_cons_self ..) hp
        simp [List.filter, hp, hq]; omega

theorem list_filter_union_inter {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length + (l.filter (fun x => p x && q x)).length =
      (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] <;> omega

theorem list_filter_eq_of_pointwise {α : Type} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.filter_cons, ha, ht]

theorem list_filter_single_nodup {N : Nat} (l : List (Fin N)) (hnd : l.Nodup)
    (x : Fin N) (hx : x ∈ l) (p : Fin N → Bool) (hp : p x = false) :
    (l.filter (sInsert p x)).length = (l.filter p).length + 1 := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hx with
    | inl heq =>
      subst heq
      have hsame : t.filter (sInsert p x) = t.filter p := by
        apply list_filter_eq_of_pointwise
        intro y hy
        exact sInsert_ne p (fun h => hna (h ▸ hy))
      simp only [List.filter_cons, sInsert_self, hp, hsame, ite_true, Bool.false_eq_true, ite_false,
        List.length_cons]
    | inr hmem =>
      have hne : a ≠ x := fun h => hna (h ▸ hmem)
      have hia : sInsert p x a = p a := sInsert_ne p hne
      have iht := ih hndt hmem
      cases hpa : p a <;>
        simp only [List.filter_cons, hia, hpa, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons] <;> omega

theorem list_filter_erase_nodup {N : Nat} (l : List (Fin N)) (hnd : l.Nodup)
    (x : Fin N) (hx : x ∈ l) (p : Fin N → Bool) (hp : p x = true) :
    (l.filter (sErase p x)).length + 1 = (l.filter p).length := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    cases List.mem_cons.mp hx with
    | inl heq =>
      subst heq
      have hsame : t.filter (sErase p x) = t.filter p := by
        apply list_filter_eq_of_pointwise
        intro y hy
        exact sErase_ne p (fun h => hna (h ▸ hy))
      simp only [List.filter_cons, sErase_self, hp, hsame, ite_true, Bool.false_eq_true, ite_false,
        List.length_cons]
    | inr hmem =>
      have hne : a ≠ x := fun h => hna (h ▸ hmem)
      have hia : sErase p x a = p a := sErase_ne p hne
      have iht := ih hndt hmem
      cases hpa : p a <;>
        simp only [List.filter_cons, hia, hpa, ite_true, Bool.false_eq_true, ite_false,
          List.length_cons] <;> omega

-- Nodup length inequality via List.erase (zero Mathlib!)
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; simp
  | cons a t ih =>
    intro l₂ hnd hsub
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    let l₂' := l₂.erase a
    have hsub' : ∀ x ∈ t, x ∈ l₂' := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      have hx2 : x ∈ l₂ := hsub x (List.mem_cons_of_mem a hx)
      exact (List.mem_erase_of_ne hne).mpr hx2
    have hlen_er : l₂'.length = l₂.length - 1 := List.length_erase_of_mem ha2
    have hpos : 0 < l₂.length := List.length_pos_of_mem ha2
    have iht := ih l₂' hndt hsub'
    simp only [List.length_cons]; omega

theorem nodup_map_of_inj {α β : Type} {f : α → β} {l : List α}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hndt (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    intro hmem
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
    have hba := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons_self ..) hfb
    exact hna (hba ▸ hb)

theorem subCard_compl {N : Nat} (S : Subset N) :
    subCard S + subCard (sCompl S) = N := by
  have h := list_filter_compl_add (List.finRange N) S
  have hlen : (List.finRange N).length = N := List.length_finRange
  show ((List.finRange N).filter S).length + ((List.finRange N).filter (fun x => !(S x))).length = N
  rw [h, hlen]

theorem subCard_le {N : Nat} (S : Subset N) : subCard S ≤ N := by
  have h := subCard_compl S; omega

theorem subCard_mono {N : Nat} {A B : Subset N} (h : isSub A B) :
    subCard A ≤ subCard B :=
  list_filter_mono (List.finRange N) A B (fun x _ hx => h x hx)

theorem subCard_strict_mono {N : Nat} {A B : Subset N} (h : isSub A B)
    (x : Fin N) (ha : A x = false) (hb : B x = true) :
    subCard A < subCard B :=
  list_filter_strict_mono (List.finRange N) A B (fun y _ hy => h y hy)
    x (List.mem_finRange x) ha hb

theorem subCard_union_add_inter {N : Nat} (A B : Subset N) :
    subCard (sUnion A B) + subCard (sInter A B) = subCard A + subCard B :=
  list_filter_union_inter (List.finRange N) A B

theorem subCard_insert_of_false {N : Nat} (S : Subset N) (x : Fin N) (hx : S x = false) :
    subCard (sInsert S x) = subCard S + 1 :=
  list_filter_single_nodup (List.finRange N) (List.nodup_finRange N) x (List.mem_finRange x) S hx

theorem subCard_erase_of_true {N : Nat} (S : Subset N) (x : Fin N) (hx : S x = true) :
    subCard (sErase S x) + 1 = subCard S :=
  list_filter_erase_nodup (List.finRange N) (List.nodup_finRange N) x (List.mem_finRange x) S hx

theorem subCard_insert_erase {N : Nat} (S : Subset N) {x y : Fin N}
    (hx : S x = true) (hy : S y = false) :
    subCard (sInsert (sErase S x) y) = subCard S := by
  have hne : y ≠ x := fun h => by rw [h] at hy; rw [hx] at hy; cases hy
  have hy' : sErase S x y = false := by rw [sErase_ne S hne]; exact hy
  have h1 := subCard_insert_of_false (sErase S x) y hy'
  have h2 := subCard_erase_of_true S x hx
  omega

theorem exists_mem_diff_of_card_lt {N : Nat} {A B : Subset N} (h : subCard A < subCard B) :
    ∃ x : Fin N, B x = true ∧ A x = false :=
  Classical.byContradiction fun hnone => by
    have hsub : isSub B A := by
      intro i hi
      cases hai : A i
      · exact absurd ⟨i, hi, hai⟩ hnone
      · rfl
    have hle := subCard_mono hsub
    omega

theorem eq_of_isSub_of_card_eq {N : Nat} {A B : Subset N} (hsub : isSub A B)
    (hcard : subCard A = subCard B) : A = B := by
  funext i
  cases ha : A i
  · cases hb : B i
    · rfl
    · exfalso; have hlt := subCard_strict_mono hsub i ha hb; omega
  · exact (hsub i ha).symm

theorem exists_false_of_card_lt_N {N : Nat} (S : Subset N) (h : subCard S < N) :
    ∃ x : Fin N, S x = false := by
  have hc := subCard_compl S
  have hpos : 0 < subCard (sCompl S) := by omega
  have hne : (List.finRange N).filter (sCompl S) ≠ [] := by
    intro heq; simp [subCard, heq] at hpos
  cases hf : (List.finRange N).filter (sCompl S) with
  | nil => exact absurd hf hne
  | cons x _ =>
    have hx : x ∈ (List.finRange N).filter (sCompl S) := by rw [hf]; exact List.mem_cons_self ..
    have hs : sCompl S x = true := (List.mem_filter.mp hx).2
    refine ⟨x, ?_⟩
    cases hsx : S x <;> simp [sCompl, hsx] at hs ⊢

theorem extend_to_card {N : Nat} (S : Subset N) (k : Nat) (hlo : subCard S ≤ k) (hhi : k ≤ N) :
    ∃ W : Subset N, isSub S W ∧ subCard W = k := by
  have hdiff : ∀ d : Nat, ∀ A : Subset N, subCard A + d = k → ∃ W, isSub A W ∧ subCard W = k := by
    intro d
    induction d with
    | zero =>
      intro A hA; exact ⟨A, fun _ h => h, by omega⟩
    | succ d ih =>
      intro A hA
      have hlt : subCard A < N := by omega
      obtain ⟨x, hx⟩ := exists_false_of_card_lt_N A hlt
      have hcard' := subCard_insert_of_false A x hx
      obtain ⟨W, hsub, hW⟩ := ih (sInsert A x) (by omega)
      refine ⟨W, fun i hi => hsub i ?_, hW⟩
      by_cases hix : i = x
      · subst hix; exact sInsert_self A i
      · rw [sInsert_ne A hix]; exact hi
  exact hdiff (k - subCard S) S (by omega)

theorem subCard_eq_zero_iff {N : Nat} (S : Subset N) :
    subCard S = 0 ↔ ∀ i : Fin N, S i = false := by
  constructor
  · intro h i
    cases hsi : S i
    · rfl
    · have hmem : i ∈ (List.finRange N).filter S :=
        List.mem_filter.mpr ⟨List.mem_finRange i, hsi⟩
      have hpos : 0 < subCard S := List.length_pos_of_mem hmem
      omega
  · intro h
    have hemp : (List.finRange N).filter S = [] := by
      cases hf : (List.finRange N).filter S with
      | nil => rfl
      | cons x _ =>
        have hx : x ∈ (List.finRange N).filter S := by rw [hf]; exact List.mem_cons_self ..
        have hsx := (List.mem_filter.mp hx).2
        rw [h x] at hsx; cases hsx
    simp [subCard, hemp]

theorem exists_true_of_card_pos {N : Nat} (S : Subset N) (h : 0 < subCard S) :
    ∃ x : Fin N, S x = true :=
  Classical.byContradiction fun hnone => by
    have hall : ∀ i, S i = false := fun i => by
      cases hi : S i
      · rfl
      · exact absurd ⟨i, hi⟩ hnone
    have hz := (subCard_eq_zero_iff S).mpr hall
    omega

-- ============================================================================
-- SECTION 2: MATROIDS, DUALITY, PAVING, COPAVING, AND SEPARATION LEMMA
-- ============================================================================

structure Matroid (N r : Nat) where
  isBasis  : Subset N → Prop
  card_eq  : ∀ B, isBasis B → subCard B = r
  nonempty : ∃ B, isBasis B
  exchange : ∀ B₁ B₂, isBasis B₁ → isBasis B₂ →
    ∀ x, B₁ x = true → B₂ x = false →
    ∃ y, B₂ y = true ∧ B₁ y = false ∧ isBasis (sInsert (sErase B₁ x) y)

def Matroid.isIndep {N r : Nat} (M : Matroid N r) (S : Subset N) : Prop :=
  ∃ B, M.isBasis B ∧ isSub S B

def Matroid.isCircuit {N r : Nat} (M : Matroid N r) (C : Subset N) : Prop :=
  ¬ M.isIndep C ∧ ∀ x, C x = true → M.isIndep (sErase C x)

def Matroid.isPaving {N r : Nat} (M : Matroid N r) : Prop :=
  ∀ S : Subset N, subCard S = r - 1 → M.isIndep S

def Matroid.isLoopless {N r : Nat} (M : Matroid N r) : Prop :=
  ∀ e : Fin N, ∃ B, M.isBasis B ∧ B e = true

theorem exists_max_nat {α : Type} (P : α → Prop) (f : α → Nat) (bound : Nat)
    (hbd : ∀ a, P a → f a ≤ bound) (hne : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → f b ≤ f a := by
  suffices h : ∀ k : Nat, (∃ a, P a ∧ bound - f a ≤ k) → ∃ a, P a ∧ ∀ b, P b → f b ≤ f a by
    obtain ⟨a₀, ha₀⟩ := hne
    exact h bound ⟨a₀, ha₀, by omega⟩
  intro k
  induction k with
  | zero =>
    rintro ⟨a, ha, hle⟩
    refine ⟨a, ha, fun b hb => ?_⟩
    have hfa := hbd a ha; have hfb := hbd b hb; omega
  | succ k ih =>
    intro hex
    by_cases hprev : ∃ a, P a ∧ bound - f a ≤ k
    · exact ih hprev
    · obtain ⟨a, ha, hle⟩ := hex
      refine ⟨a, ha, fun b hb => ?_⟩
      have hfa := hbd a ha; have hfb := hbd b hb
      have hnb : ¬ (bound - f b ≤ k) := fun hk => hprev ⟨b, hb, hk⟩
      omega

theorem Matroid.coexchange {N r : Nat} (M : Matroid N r)
    {B₁ B₂ : Subset N} (h1 : M.isBasis B₁) (h2 : M.isBasis B₂)
    {x : Fin N} (hx2 : B₂ x = true) (hx1 : B₁ x = false) :
    ∃ y, B₁ y = true ∧ B₂ y = false ∧ M.isBasis (sInsert (sErase B₁ y) x) := by
  let P : Subset N → Prop := fun B =>
    M.isBasis B ∧ isSub (sInter B₁ B₂) B ∧ isSub B (sUnion B₁ B₂) ∧ B x = true
  have hP2 : P B₂ := ⟨h2,
    fun i hi => by simp [sInter] at hi; exact hi.2,
    fun i hi => by simp [sUnion, hi],
    hx2⟩
  obtain ⟨B, hB, hmax⟩ := exists_max_nat P (fun B => subCard (sInter B B₁)) r
    (fun B hPB => by
      have := subCard_mono (A := sInter B B₁) (B := B) (fun i hi => (Bool.and_eq_true .. |>.mp hi).1)
      rw [M.card_eq B hPB.1] at this; exact this)
    ⟨B₂, hP2⟩
  have hBr : subCard B = r := M.card_eq B hB.1
  have hB1r : subCard B₁ = r := M.card_eq B₁ h1
  have hne_x : sInter B B₁ x = false := by simp [sInter, hx1]
  have hlt_r : subCard (sInter B B₁) < r := by
    rw [← hBr]
    exact subCard_strict_mono (fun i hi => (Bool.and_eq_true .. |>.mp hi).1) x hne_x hB.2.2.2
  have heq_rm1 : subCard (sInter B B₁) + 1 = r :=
    Classical.byContradiction fun hne => by
      have hlt2 : subCard (sInter B B₁) + 1 < r := by omega
      have herB : subCard (sErase B x) + 1 = r := by
        have := subCard_erase_of_true B x hB.2.2.2; omega
      have hlt_er : subCard (sInter B B₁) < subCard (sErase B x) := by omega
      obtain ⟨z, hz_er, hz_not_inter⟩ := exists_mem_diff_of_card_lt hlt_er
      have hzx : z ≠ x := fun h => by subst h; rw [sErase_self] at hz_er; cases hz_er
      have hzB : B z = true := by rwa [sErase_ne B hzx] at hz_er
      have hzB1 : B₁ z = false := by
        cases h' : B₁ z
        · rfl
        · simp [sInter, hzB, h'] at hz_not_inter
      obtain ⟨w, hwB1, hwB, hB'⟩ := M.exchange B B₁ hB.1 h1 z hzB hzB1
      let B' := sInsert (sErase B z) w
      have hPB' : P B' := by
        refine ⟨hB', ?_, ?_, ?_⟩
        · intro i hi
          have hi1 : B₁ i = true := (Bool.and_eq_true .. |>.mp hi).1
          have hiz : i ≠ z := fun h => by subst h; rw [hzB1] at hi1; cases hi1
          dsimp only [B']
          by_cases hiw : i = w
          · subst hiw; exact sInsert_self _ _
          · rw [sInsert_ne _ hiw, sErase_ne _ hiz]; exact hB.2.1 i hi
        · intro i hi
          dsimp only [B'] at hi
          by_cases hiw : i = w
          · subst hiw; simp [sUnion, hwB1]
          · rw [sInsert_ne _ hiw] at hi
            by_cases hiz : i = z
            · subst hiz; rw [sErase_self] at hi; cases hi
            · rw [sErase_ne _ hiz] at hi; exact hB.2.2.1 i hi
        · dsimp only [B']
          by_cases hxw : x = w
          · subst hxw; exact sInsert_self _ _
          · rw [sInsert_ne _ hxw, sErase_ne _ hzx.symm]; exact hB.2.2.2
      have hsub_int : isSub (sInter B B₁) (sInter B' B₁) := by
        intro i hi
        have ⟨hiB, hi1⟩ := Bool.and_eq_true .. |>.mp hi
        have hiz : i ≠ z := fun h => by subst h; rw [hzB1] at hi1; cases hi1
        have hiB' : B' i = true := by
          dsimp only [B']
          by_cases hiw : i = w
          · subst hiw; exact sInsert_self _ _
          · rw [sInsert_ne _ hiw, sErase_ne _ hiz]; exact hiB
        exact Bool.and_eq_true .. |>.mpr ⟨hiB', hi1⟩
      have hw_old : sInter B B₁ w = false := by simp [sInter, hwB]
      have hw_new : sInter B' B₁ w = true := by
        have : B' w = true := sInsert_self _ _
        simp [sInter, this, hwB1]
      have hstrict := subCard_strict_mono hsub_int w hw_old hw_new
      have hle := hmax B' hPB'
      omega
  have hltB1 : subCard (sInter B B₁) < subCard B₁ := by omega
  obtain ⟨y, hyB1, hy_not_int⟩ := exists_mem_diff_of_card_lt hltB1
  have hyB : B y = false := by
    cases h' : B y
    · rfl
    · simp [sInter, h', hyB1] at hy_not_int
  have hyB2 : B₂ y = false := by
    cases h' : B₂ y
    · rfl
    · have : sInter B₁ B₂ y = true := by simp [sInter, hyB1, h']
      have := hB.2.1 y this
      rw [hyB] at this; cases this
  have hsub_eq : isSub (sInsert (sErase B₁ y) x) B := by
    intro i hi
    by_cases hix : i = x
    · subst hix; exact hB.2.2.2
    · rw [sInsert_ne _ hix] at hi
      by_cases hiy : i = y
      · subst hiy; rw [sErase_self] at hi; cases hi
      · rw [sErase_ne _ hiy] at hi
        cases hiB : B i
        · exfalso
          have hsub_er : isSub (sInter B B₁) (sErase (sErase B₁ y) i) := by
            intro j hj
            have ⟨hjB, hj1⟩ := Bool.and_eq_true .. |>.mp hj
            have hjy : j ≠ y := fun h => by subst h; rw [hyB] at hjB; cases hjB
            have hji : j ≠ i := fun h => by subst h; rw [hiB] at hjB; cases hjB
            rw [sErase_ne _ hji, sErase_ne _ hjy]; exact hj1
          have hc1 := subCard_erase_of_true B₁ y hyB1
          have hi_er : sErase B₁ y i = true := by rw [sErase_ne _ hiy]; exact hi
          have hc2 := subCard_erase_of_true (sErase B₁ y) i hi_er
          have hle := subCard_mono hsub_er
          omega
        · rfl
  have hcard_eq' : subCard (sInsert (sErase B₁ y) x) = subCard B := by
    rw [subCard_insert_erase B₁ hyB1 hx1, hB1r, hBr]
  have hBeq : sInsert (sErase B₁ y) x = B := eq_of_isSub_of_card_eq hsub_eq hcard_eq'
  exact ⟨y, hyB1, hyB2, hBeq ▸ hB.1⟩

def Matroid.dual {N r : Nat} (M : Matroid N r) : Matroid N (N - r) where
  isBasis D := M.isBasis (sCompl D)
  card_eq D hD := by
    have hc := subCard_compl D
    have hM := M.card_eq (sCompl D) hD
    omega
  nonempty := by
    obtain ⟨B, hB⟩ := M.nonempty
    refine ⟨sCompl B, ?_⟩
    have : sCompl (sCompl B) = B := by funext i; simp [sCompl]
    rwa [this]
  exchange D₁ D₂ h1 h2 x hx1 hx2 := by
    have hxB1 : sCompl D₁ x = false := by simp [sCompl, hx1]
    have hxB2 : sCompl D₂ x = true := by simp [sCompl, hx2]
    obtain ⟨y, hyB1, hyB2, hB'⟩ := M.coexchange h1 h2 hxB2 hxB1
    have hyD1 : D₁ y = false := by cases h : D₁ y <;> simp [sCompl, h] at hyB1 ⊢
    have hyD2 : D₂ y = true := by cases h : D₂ y <;> simp [sCompl, h] at hyB2 ⊢
    refine ⟨y, hyD2, hyD1, ?_⟩
    have heq : sCompl (sInsert (sErase D₁ x) y) = sInsert (sErase (sCompl D₁) y) x := by
      funext i
      by_cases hiy : i = y
      · subst hiy
        have hne : i ≠ x := fun h => by subst h; rw [hx1] at hyD1; cases hyD1
        simp [sCompl, sInsert_self, sInsert_ne _ hne, sErase_self]
      · by_cases hix : i = x
        · subst hix; simp [sCompl, sInsert_self, sInsert_ne _ hiy, sErase_self]
        · simp [sCompl, sInsert_ne _ hiy, sInsert_ne _ hix, sErase_ne _ hix, sErase_ne _ hiy]
    rwa [heq]

def Matroid.isCopaving {N r : Nat} (M : Matroid N r) : Prop :=
  M.dual.isPaving

theorem Matroid.copaving_spanning {N r : Nat} (M : Matroid N r) (hr : r < N)
    (hcop : M.isCopaving) :
    ∀ W : Subset N, subCard W = r + 1 → ∃ B, M.isBasis B ∧ isSub B W := by
  intro W hW
  have hWc : subCard (sCompl W) = (N - r) - 1 := by
    have := subCard_compl W; omega
  obtain ⟨D, hD, hsub⟩ := hcop (sCompl W) hWc
  refine ⟨sCompl D, hD, fun i hi => ?_⟩
  cases hWi : W i
  · exfalso
    have hci : sCompl W i = true := by simp [sCompl, hWi]
    have hDi : D i = true := hsub i hci
    simp [sCompl, hDi] at hi
  · rfl

theorem Matroid.fundamental_circuit_exchange {N r : Nat} (M : Matroid N r)
    {B C : Subset N} {z x : Fin N}
    (hB : M.isBasis B) (hzB : B z = false)
    (hC : M.isCircuit C) (hCsub : isSub C (sInsert B z))
    (hxC : C x = true) (hxz : x ≠ z) :
    M.isBasis (sInsert (sErase B x) z) := by
  have hxB : B x = true := by
    have := hCsub x hxC; rwa [sInsert_ne B hxz] at this
  obtain ⟨B₀, hB₀, hsub₀⟩ := hC.2 x hxC
  let P : Subset N → Prop := fun B' => M.isBasis B' ∧ isSub (sErase C x) B'
  obtain ⟨B', hB', hmax⟩ := exists_max_nat P (fun B' => subCard (sInter B' B)) r
    (fun B' hPB' => by
      have := subCard_mono (A := sInter B' B) (B := B') (fun i hi => (Bool.and_eq_true .. |>.mp hi).1)
      rw [M.card_eq B' hPB'.1] at this; exact this)
    ⟨B₀, hB₀, hsub₀⟩
  have hzC : C z = true := by
    cases hz' : C z
    · exfalso; apply hC.1
      refine ⟨B, hB, fun i hi => ?_⟩
      have hiz : i ≠ z := fun h => by subst h; rw [hz'] at hi; cases hi
      have := hCsub i hi; rwa [sInsert_ne B hiz] at this
    · rfl
  have hxB' : B' x = false := by
    cases hx' : B' x
    · rfl
    · exfalso; apply hC.1
      refine ⟨B', hB'.1, fun i hi => ?_⟩
      by_cases hix : i = x
      · subst hix; exact hx'
      · exact hB'.2 i (by rw [sErase_ne C hix]; exact hi)
  have hB'sub : isSub B' (sInsert B z) := by
    intro y hyB'
    by_cases hyz : y = z
    · subst hyz; exact sInsert_self B y
    · rw [sInsert_ne B hyz]
      cases hyB : B y
      · exfalso
        have hyC : C y = false := by
          cases h' : C y
          · rfl
          · have := hCsub y h'; rw [sInsert_ne B hyz, hyB] at this; cases this
        obtain ⟨w, hwB, hwB', hB''⟩ := M.exchange B' B hB'.1 hB y hyB' hyB
        let B'' := sInsert (sErase B' y) w
        have hPB'' : P B'' := by
          refine ⟨hB'', fun i hi => ?_⟩
          have hiy : i ≠ y := fun h => by
            subst h
            by_cases hix : i = x
            · subst hix; rw [sErase_self] at hi; cases hi
            · rw [sErase_ne C hix, hyC] at hi; cases hi
          dsimp only [B'']
          by_cases hiw : i = w
          · subst hiw; exact sInsert_self _ _
          · rw [sInsert_ne _ hiw, sErase_ne _ hiy]; exact hB'.2 i hi
        have hsub_int : isSub (sInter B' B) (sInter B'' B) := by
          intro i hi
          have ⟨hiB', hiB⟩ := Bool.and_eq_true .. |>.mp hi
          have hiy : i ≠ y := fun h => by subst h; rw [hyB] at hiB; cases hiB
          have hiB'' : B'' i = true := by
            dsimp only [B'']
            by_cases hiw : i = w
            · subst hiw; exact sInsert_self _ _
            · rw [sInsert_ne _ hiw, sErase_ne _ hiy]; exact hiB'
          exact Bool.and_eq_true .. |>.mpr ⟨hiB'', hiB⟩
        have hwB'' : B'' w = true := sInsert_self _ _
        have hstrict := subCard_strict_mono hsub_int w
          (by simp [sInter, hwB']) (by simp [sInter, hwB'', hwB])
        have hle := hmax B'' hPB''
        omega
      · rfl
  have hsub_fin : isSub B' (sInsert (sErase B x) z) := by
    intro i hi
    by_cases hiz : i = z
    · subst hiz; exact sInsert_self _ _
    · rw [sInsert_ne _ hiz]
      have hix : i ≠ x := fun h => by subst h; rw [hxB'] at hi; cases hi
      rw [sErase_ne B hix]
      have := hB'sub i hi; rwa [sInsert_ne B hiz] at this
  have hcard_eq' : subCard B' = subCard (sInsert (sErase B x) z) := by
    rw [M.card_eq B' hB'.1, subCard_insert_erase B hxB hzB, M.card_eq B hB]
  have heq := eq_of_isSub_of_card_eq hsub_fin hcard_eq'
  exact heq ▸ hB'.1

theorem Matroid.copaving_circuit_union_ge {N r : Nat} (M : Matroid N r) (hr : r < N)
    (hcop : M.isCopaving) {C₁ C₂ : Subset N}
    (h1 : M.isCircuit C₁) (h2 : M.isCircuit C₂) (hne : C₁ ≠ C₂) :
    r + 2 ≤ subCard (sUnion C₁ C₂) :=
  Classical.byContradiction fun hlt => by
    have hle : subCard (sUnion C₁ C₂) ≤ r + 1 := by omega
    obtain ⟨W, hWsub, hWcard⟩ := extend_to_card (sUnion C₁ C₂) (r + 1) hle (by omega)
    obtain ⟨B, hB, hBW⟩ := M.copaving_spanning hr hcop W hWcard
    have hBr : subCard B = r := M.card_eq B hB
    obtain ⟨z, hzW, hzB⟩ := exists_mem_diff_of_card_lt (by omega : subCard B < subCard W)
    have hWeq : sInsert B z = W := by
      apply eq_of_isSub_of_card_eq
      · intro i hi
        by_cases hiz : i = z
        · subst hiz; exact hzW
        · rw [sInsert_ne B hiz] at hi; exact hBW i hi
      · rw [subCard_insert_of_false B z hzB, hBr, hWcard]
    have hC1sub : isSub C₁ (sInsert B z) := fun i hi => hWeq ▸ hWsub i (by simp [sUnion, hi])
    have hC2sub : isSub C₂ (sInsert B z) := fun i hi => hWeq ▸ hWsub i (by simp [sUnion, hi])
    have hnot_sub : ¬ isSub C₁ C₂ := by
      intro h12; apply hne; funext i
      cases hc1 : C₁ i
      · cases hc2 : C₂ i
        · rfl
        · exfalso
          obtain ⟨B', hB', hsub'⟩ := h2.2 i hc2
          apply h1.1
          refine ⟨B', hB', fun j hj => hsub' j ?_⟩
          have hji : j ≠ i := fun h => by subst h; rw [hc1] at hj; cases hj
          rw [sErase_ne C₂ hji]; exact h12 j hj
      · exact (h12 i hc1).symm
    have hex : ∃ x, C₁ x = true ∧ C₂ x = false :=
      Classical.byContradiction fun hnone => hnot_sub fun i hi => by
        cases hc2 : C₂ i
        · exact absurd ⟨i, hi, hc2⟩ hnone
        · rfl
    obtain ⟨x, hx1, hx2⟩ := hex
    have hz2 : C₂ z = true := by
      cases hz' : C₂ z
      · exfalso; apply h2.1
        refine ⟨B, hB, fun i hi => ?_⟩
        have hiz : i ≠ z := fun h => by subst h; rw [hz'] at hi; cases hi
        have := hC2sub i hi; rwa [sInsert_ne B hiz] at this
      · rfl
    have hxz : x ≠ z := fun h => by subst h; rw [hz2] at hx2; cases hx2
    have hB' := M.fundamental_circuit_exchange hB hzB h1 hC1sub hx1 hxz
    apply h2.1
    refine ⟨sInsert (sErase B x) z, hB', fun i hi => ?_⟩
    by_cases hiz : i = z
    · subst hiz; exact sInsert_self _ _
    · rw [sInsert_ne _ hiz]
      have hix : i ≠ x := fun h => by subst h; rw [hx2] at hi; cases hi
      rw [sErase_ne B hix]
      have := hC2sub i hi; rwa [sInsert_ne B hiz] at this

theorem Matroid.circuit_card_ge_two {N r : Nat} (M : Matroid N r) (hll : M.isLoopless)
    {C : Subset N} (hC : M.isCircuit C) : 2 ≤ subCard C :=
  Classical.byContradiction fun hlt => by
    cases hcard : subCard C with
    | zero =>
      apply hC.1
      obtain ⟨B, hB⟩ := M.nonempty
      exact ⟨B, hB, fun i hi => by have := (subCard_eq_zero_iff C).mp hcard i; rw [this] at hi; cases hi⟩
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      obtain ⟨x, hx⟩ := exists_true_of_card_pos C (by omega)
      obtain ⟨B, hB, hxB⟩ := hll x
      apply hC.1
      refine ⟨B, hB, fun i hi => ?_⟩
      by_cases hix : i = x
      · subst hix; exact hxB
      · exfalso
        have h1 := subCard_erase_of_true C x hx
        have h0 : subCard (sErase C x) = 0 := by omega
        have hf := (subCard_eq_zero_iff (sErase C x)).mp h0 i
        rw [sErase_ne C hix, hi] at hf; cases hf

theorem Matroid.exists_circuit_sub_of_dep {N r : Nat} (M : Matroid N r)
    {S : Subset N} (hdep : ¬ M.isIndep S) :
    ∃ C : Subset N, M.isCircuit C ∧ isSub C S := by
  suffices h : ∀ k : Nat, ∀ A : Subset N, subCard A ≤ k → ¬ M.isIndep A →
      ∃ C, M.isCircuit C ∧ isSub C A by
    exact h (subCard S) S (Nat.le_refl _) hdep
  intro k
  induction k with
  | zero =>
    intro A hA hdepA
    exfalso; apply hdepA
    obtain ⟨B, hB⟩ := M.nonempty
    have hz : subCard A = 0 := by omega
    exact ⟨B, hB, fun i hi => by rw [(subCard_eq_zero_iff A).mp hz i] at hi; cases hi⟩
  | succ k ih =>
    intro A hA hdepA
    by_cases hmin : ∀ x, A x = true → M.isIndep (sErase A x)
    · exact ⟨A, ⟨hdepA, hmin⟩, fun _ h => h⟩
    · have hex : ∃ x, A x = true ∧ ¬ M.isIndep (sErase A x) :=
        Classical.byContradiction fun hnone => hmin fun x hx =>
          Classical.byContradiction fun hdep' => hnone ⟨x, hx, hdep'⟩
      obtain ⟨x, hx, hdep'⟩ := hex
      have hcard' := subCard_erase_of_true A x hx
      obtain ⟨C, hC, hCsub⟩ := ih (sErase A x) (by omega) hdep'
      refine ⟨C, hC, fun i hi => ?_⟩
      have := hCsub i hi
      by_cases hix : i = x
      · subst hix; rw [sErase_self] at this; cases this
      · rwa [sErase_ne A hix] at this

theorem Matroid.basis_iff_no_circuit {N r : Nat} (M : Matroid N r)
    {T : Subset N} (hT : subCard T = r) :
    M.isBasis T ↔ ∀ C : Subset N, M.isCircuit C → ¬ isSub C T := by
  constructor
  · intro hB C hC hCT; exact hC.1 ⟨T, hB, hCT⟩
  · intro hno
    have hind : M.isIndep T :=
      Classical.byContradiction fun hdep => by
        obtain ⟨C, hC, hCT⟩ := M.exists_circuit_sub_of_dep hdep
        exact hno C hC hCT
    obtain ⟨B, hB, hTB⟩ := hind
    have heq := eq_of_isSub_of_card_eq hTB (by rw [hT, M.card_eq B hB])
    exact heq ▸ hB

-- ============================================================================
-- SECTION 3: GRID INDEXING & COLUMN CARDINALITY
-- ============================================================================

def gridIdx {n : Nat} (r c : Fin n) : Fin (n * n) :=
  ⟨r.val * n + c.val, by
    have hr := r.isLt; have hc := c.isLt
    have h1 : (r.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

theorem gridIdx_inj {n : Nat} {r₁ c₁ r₂ c₂ : Fin n}
    (h : gridIdx r₁ c₁ = gridIdx r₂ c₂) : r₁ = r₂ ∧ c₁ = c₂ := by
  have hv : r₁.val * n + c₁.val = r₂.val * n + c₂.val := congrArg Fin.val h
  have hc1 := c₁.isLt; have hc2 := c₂.isLt
  have hdiv1 : (r₁.val * n + c₁.val) / n = r₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc1, Nat.add_zero]
  have hdiv2 : (r₂.val * n + c₂.val) / n = r₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc2, Nat.add_zero]
  have hr : r₁.val = r₂.val := by rw [← hdiv1, hv, hdiv2]
  have hc : c₁.val = c₂.val := by rw [hr] at hv; omega
  exact ⟨Fin.ext hr, Fin.ext hc⟩

def colSubset {n : Nat} (p : Fin n → Fin n → Fin n) (j : Fin n) : Subset (n * n) :=
  fun e =>
    if h : n > 0 then
      let r : Fin n := ⟨e.val / n, Nat.div_lt_of_lt_mul e.isLt⟩
      let c : Fin n := ⟨e.val % n, Nat.mod_lt e.val h⟩
      p r j == c
    else false

theorem colSubset_gridIdx {n : Nat} (p : Fin n → Fin n → Fin n) (j r c : Fin n) :
    colSubset p j (gridIdx r c) = (p r j == c) := by
  have hn : n > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hdiv : (r.val * n + c.val) / n = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (r.val * n + c.val) % n = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [colSubset, gridIdx, hn, dite_true]
  have hr : (⟨(r.val * n + c.val) / n, Nat.div_lt_of_lt_mul (gridIdx r c).isLt⟩ : Fin n) = r :=
    Fin.ext hdiv
  have hc : (⟨(r.val * n + c.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = c :=
    Fin.ext hmod
  simp only [hr, hc]

theorem gridIdx_decomp {n : Nat} (hn : n > 0) (e : Fin (n * n)) :
    e = gridIdx ⟨e.val / n, Nat.div_lt_of_lt_mul e.isLt⟩ ⟨e.val % n, Nat.mod_lt e.val hn⟩ := by
  apply Fin.ext
  show e.val = e.val / n * n + e.val % n
  have h := Nat.div_add_mod e.val n
  rw [Nat.mul_comm] at h
  exact h.symm

theorem subCard_colSubset {n : Nat} (p : Fin n → Fin n → Fin n) (j : Fin n) :
    subCard (colSubset p j) = n := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    have hn : m + 1 > 0 := Nat.succ_pos m
    let l := (List.finRange ((m + 1) * (m + 1))).filter (colSubset p j)
    let img := (List.finRange (m + 1)).map (fun r => gridIdx r (p r j))
    have hnd_l : l.Nodup := (List.nodup_finRange _).filter _
    have hnd_img : img.Nodup := nodup_map_of_inj (List.nodup_finRange _)
      (fun a _ b _ hab => (gridIdx_inj hab).1)
    have hsub1 : ∀ x ∈ l, x ∈ img := by
      intro x hx
      have hcol := (List.mem_filter.mp hx).2
      let r : Fin (m + 1) := ⟨x.val / (m + 1), Nat.div_lt_of_lt_mul x.isLt⟩
      let c : Fin (m + 1) := ⟨x.val % (m + 1), Nat.mod_lt x.val hn⟩
      have hx_eq : x = gridIdx r c := gridIdx_decomp hn x
      rw [hx_eq, colSubset_gridIdx] at hcol
      have hpc : p r j = c := (beq_fin_eq ..).mp hcol
      rw [hx_eq, ← hpc]
      exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
    have hsub2 : ∀ x ∈ img, x ∈ l := by
      intro x hx
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      rw [colSubset_gridIdx]; simp
    have hle1 : l.length ≤ img.length := nodup_length_le_of_subset l img hnd_l hsub1
    have hle2 : img.length ≤ l.length := nodup_length_le_of_subset img l hnd_img hsub2
    have himg : img.length = m + 1 := by simp [img]
    show l.length = m + 1
    omega

-- ============================================================================
-- SECTION 4: FINITE ENUMERATION, PERMUTATION SYMMETRY, AND DOUBLE COUNTING
-- ============================================================================

def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ a b, f a = f b → a = b) ∧ (∀ y, ∃ x, f x = y)

def consFin {m : Nat} {α : Type} (a : α) (f : Fin m → α) : Fin (m + 1) → α :=
  fun i => if h : i.val = 0 then a else f ⟨i.val - 1, by omega⟩

theorem consFin_zero {m : Nat} {α : Type} (a : α) (f : Fin m → α) :
    consFin a f (0 : Fin (m + 1)) = a := by
  simp [consFin]

theorem consFin_zero_mk {m : Nat} {α : Type} (a : α) (f : Fin m → α) :
    consFin a f ⟨0, Nat.succ_pos m⟩ = a := by
  simp [consFin]

theorem consFin_succ {m : Nat} {α : Type} (a : α) (f : Fin m → α) (i : Fin m) :
    consFin a f i.succ = f i := by
  simp [consFin, Fin.succ]

theorem consFin_inj {m : Nat} {α : Type} {a₁ a₂ : α} {f₁ f₂ : Fin m → α}
    (h : consFin a₁ f₁ = consFin a₂ f₂) : a₁ = a₂ ∧ f₁ = f₂ := by
  constructor
  · have h0 := congrFun h (0 : Fin (m + 1))
    rw [consFin_zero, consFin_zero] at h0; exact h0
  · funext i
    have hi := congrFun h i.succ
    rw [consFin_succ, consFin_succ] at hi; exact hi

theorem consFin_eta {m : Nat} {α : Type} (g : Fin (m + 1) → α) :
    g = consFin (g ⟨0, Nat.succ_pos m⟩) (fun i => g i.succ) := by
  funext i
  cases i with
  | mk v hv =>
    cases v with
    | zero => simp [consFin]
    | succ k => simp [consFin, Fin.succ]

-- Generic product enumeration of `Fin m → α` given a finite universe `U : List α`
def allMaps {α : Type} (U : List α) : (m : Nat) → List (Fin m → α)
  | 0 => [Fin.elim0]
  | m + 1 => U.flatMap (fun a => (allMaps U m).map (consFin a))

theorem list_length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (k : Nat)
    (hk : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, hk a (List.mem_cons_self ..),
        ih (fun x hx => hk x (List.mem_cons_of_mem _ hx)), List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map (fun x => f x + g x)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, ih]; omega

theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, ih, Nat.succ_mul]; omega

theorem list_sum_map_mul_right {α : Type} (l : List α) (f : α → Nat) (c : Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, ih, Nat.add_mul]

theorem list_sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem list_sum_map_le {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a (List.mem_cons_self ..)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [List.map_cons, List.sum_cons]; omega

theorem list_sum_map_lt {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) (x₀ : α) (hx₀ : x₀ ∈ l) (hlt : f x₀ < g x₀) :
    (l.map f).sum < (l.map g).sum := by
  induction l with
  | nil => cases hx₀
  | cons a t ih =>
    cases List.mem_cons.mp hx₀ with
    | inl heq =>
      subst heq
      have ht := list_sum_map_le t f g (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp [List.map_cons, List.sum_cons]; omega
    | inr hmem =>
      have ha := h a (List.mem_cons_self ..)
      have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hmem
      simp [List.map_cons, List.sum_cons]; omega

theorem list_sum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Nat) :
    (la.map (fun a => (lb.map (fun b => f a b)).sum)).sum =
    (lb.map (fun b => (la.map (fun a => f a b)).sum)).sum := by
  induction la with
  | nil =>
    have h0 : ∀ l : List β, (l.map (fun _ => (0 : Nat))).sum = 0 := by
      intro l; induction l with | nil => rfl | cons _ t ih => simp only [List.map_cons, List.sum_cons, ih, Nat.zero_add]
    simp only [List.map_nil, List.sum_nil]
    exact (h0 lb).symm
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

theorem list_filter_flatMap {α β : Type} (l : List α) (f : α → List β) (p : β → Bool) :
    (l.flatMap f).filter p = l.flatMap (fun a => (f a).filter p) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.filter_append, ih]

theorem list_length_flatMap {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map (fun a => (f a).length)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

theorem nodup_flatMap_disjoint {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hnd_f : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ x, x ∈ f a₁ → x ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hnd_f a (List.mem_cons_self ..),
      ih hndt (fun x hx => hnd_f x (List.mem_cons_of_mem _ hx))
        (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)),
      ?_⟩
    intro x hxa y hyt hxy
    subst hxy
    obtain ⟨b, hbt, hxb⟩ := List.mem_flatMap.mp hyt
    have hab : a ≠ b := fun h => hna (h ▸ hbt)
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hbt) hab x hxa hxb

theorem allMaps_length {α : Type} (U : List α) (m : Nat) :
    (allMaps U m).length = U.length ^ m := by
  induction m with
  | zero => simp [allMaps]
  | succ m ih =>
    rw [allMaps, list_length_flatMap_const U _ (U.length ^ m)]
    · rw [Nat.pow_succ, Nat.mul_comm]
    · intro a _; simp [ih]

theorem allMaps_mem_of_pointwise {α : Type} (U : List α) :
    ∀ (m : Nat) (f : Fin m → α), (∀ i, f i ∈ U) → f ∈ allMaps U m := by
  intro m
  induction m with
  | zero =>
    intro f _
    have heq : f = Fin.elim0 := by funext i; exact Fin.elim0 i
    subst heq; simp [allMaps]
  | succ m ih =>
    intro f hf
    rw [consFin_eta f, allMaps, List.mem_flatMap]
    exact ⟨f ⟨0, Nat.succ_pos m⟩, hf _, List.mem_map.mpr ⟨fun i => f i.succ, ih _ (fun i => hf i.succ), rfl⟩⟩

theorem allMaps_complete {α : Type} (U : List α) (hU : ∀ a : α, a ∈ U) (m : Nat)
    (f : Fin m → α) : f ∈ allMaps U m :=
  allMaps_mem_of_pointwise U m f (fun i => hU (f i))

theorem allMaps_nodup {α : Type} (U : List α) (hndU : U.Nodup) (m : Nat) :
    (allMaps U m).Nodup := by
  induction m with
  | zero => simp [allMaps]
  | succ m ih =>
    apply nodup_flatMap_disjoint hndU
    · intro a _
      exact nodup_map_of_inj ih (fun f₁ _ f₂ _ h => (consFin_inj h).2)
    · intro a₁ _ a₂ _ hne g hg1 hg2
      obtain ⟨f₁, _, rfl⟩ := List.mem_map.mp hg1
      obtain ⟨f₂, _, heq⟩ := List.mem_map.mp hg2
      exact hne (consFin_inj heq).1.symm

-- Exact pigeonhole lemmas on finite lists (pure Nat, zero Rationals!)
theorem exists_zero_of_sum_lt {α : Type} (l : List α) (f : α → Nat)
    (h : (l.map f).sum < l.length) : ∃ x ∈ l, f x = 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h
    cases hfa : f a with
    | zero => exact ⟨a, List.mem_cons_self .., hfa⟩
    | succ k =>
      have h' : (t.map f).sum < t.length := by omega
      obtain ⟨x, hx, hfx⟩ := ih h'
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

theorem exists_zero_of_sum_le_of_ge_two {α : Type} (l : List α) (f : α → Nat)
    (h : (l.map f).sum ≤ l.length) (x₀ : α) (hx₀ : x₀ ∈ l) (h2 : 2 ≤ f x₀) :
    ∃ x ∈ l, f x = 0 := by
  induction l with
  | nil => cases hx₀
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at h
    cases List.mem_cons.mp hx₀ with
    | inl heq =>
      subst heq
      have hlt : (t.map f).sum < t.length := by omega
      obtain ⟨x, hx, hfx⟩ := exists_zero_of_sum_lt t f hlt
      exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
    | inr hmem =>
      cases hfa : f a with
      | zero => exact ⟨a, List.mem_cons_self .., hfa⟩
      | succ k =>
        have hle' : (t.map f).sum ≤ t.length := by omega
        obtain ⟨x, hx, hfx⟩ := ih hle' hmem
        exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

-- Exact product filter-counting lemma on `allMaps U m`!
theorem count_allMaps_filter {α : Type} (U : List α) (m : Nat) (cond : Fin m → α → Bool) :
    ((allMaps U m).filter (fun f => (List.finRange m).all (fun i => cond i (f i)))).length =
      ((List.finRange m).map (fun i => (U.filter (cond i)).length)).foldl (· * ·) 1 := by
  -- Helper: foldl mul with initial accumulator
  have hfold : ∀ (l : List Nat) (acc : Nat), l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x t ih =>
      intro acc
      simp only [List.foldl_cons, Nat.one_mul]
      rw [ih (acc * x), ih x, Nat.mul_assoc]
  induction m with
  | zero =>
    simp [allMaps, List.finRange]
  | succ m ih =>
    rw [allMaps, list_filter_flatMap, list_length_flatMap]
    have hfin : List.finRange (m + 1) = (0 : Fin (m + 1)) :: (List.finRange m).map Fin.succ :=
      List.finRange_succ
    have hstep : ∀ a ∈ U,
        (((allMaps U m).map (consFin a)).filter
          (fun f => (List.finRange (m + 1)).all (fun i => cond i (f i)))).length =
        if cond 0 a then
          ((allMaps U m).filter (fun f => (List.finRange m).all (fun i => cond i.succ (f i)))).length
        else 0 := by
      intro a _
      rw [List.filter_map, List.length_map]
      have hpred : ∀ f : Fin m → α,
          ((fun g => (List.finRange (m + 1)).all (fun i => cond i (g i))) ∘ consFin a) f =
          (cond 0 a && (List.finRange m).all (fun i => cond i.succ (f i))) := by
        intro f
        change (List.finRange (m + 1)).all (fun i => cond i (consFin a f i)) = _
        rw [hfin, List.all_cons, consFin_zero, List.all_map]
        rfl
      have hfilt : (allMaps U m).filter ((fun g => (List.finRange (m + 1)).all (fun i => cond i (g i))) ∘ consFin a) =
          (allMaps U m).filter (fun f => cond 0 a && (List.finRange m).all (fun i => cond i.succ (f i))) :=
        list_filter_eq_of_pointwise _ _ _ (fun f _ => hpred f)
      rw [hfilt]
      cases hc0 : cond 0 a
      · simp
      · simp
    let tailVal := ((allMaps U m).filter (fun f => (List.finRange m).all (fun i => cond i.succ (f i)))).length
    have hsum_eq : (U.map (fun a => (((allMaps U m).map (consFin a)).filter
          (fun f => (List.finRange (m + 1)).all (fun i => cond i (f i)))).length)).sum =
        (U.filter (cond 0)).length * tailVal := by
      have haux : ∀ l : List α, (∀ a ∈ l, a ∈ U) →
          (l.map (fun a => (((allMaps U m).map (consFin a)).filter
            (fun f => (List.finRange (m + 1)).all (fun i => cond i (f i)))).length)).sum =
          (l.filter (cond 0)).length * tailVal := by
        intro l hl
        induction l with
        | nil => simp
        | cons a t iht =>
          have haU := hl a (List.mem_cons_self ..)
          have htU := fun x hx => hl x (List.mem_cons_of_mem _ hx)
          rw [List.map_cons, List.sum_cons, hstep a haU, iht htU]
          cases hc0 : cond 0 a
          · simp only [hc0, Bool.false_eq_true, ite_false, Nat.zero_add, List.filter_cons]
          · simp only [hc0, ite_true, List.filter_cons, List.length_cons]
            change tailVal + (t.filter (cond 0)).length * tailVal = ((t.filter (cond 0)).length + 1) * tailVal
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact haux U (fun _ h => h)
    rw [hsum_eq]
    have iht := ih (fun i => cond i.succ)
    change (U.filter (cond 0)).length * tailVal = _
    rw [hfin, List.map_cons, List.map_map, List.foldl_cons, Nat.one_mul, hfold]
    dsimp only [tailVal]
    rw [iht]
    rfl

-- Helper: product of `a` (k times) and `b` (m - k times) equals `a ^ k * b ^ (m - k)`
theorem foldl_mul_if {m : Nat} (p : Fin m → Bool) (a b : Nat) :
    ((List.finRange m).map (fun i => if p i then a else b)).foldl (· * ·) 1 =
      a ^ ((List.finRange m).filter p).length * b ^ ((List.finRange m).filter (fun i => !(p i))).length := by
  have hfold : ∀ (l : List Nat) (acc : Nat), l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x t ih => intro acc; simp only [List.foldl_cons, Nat.one_mul]; rw [ih (acc * x), ih x, Nat.mul_assoc]
  have hgen : ∀ (l : List (Fin m)),
      (l.map (fun i => if p i then a else b)).foldl (· * ·) 1 =
        a ^ (l.filter p).length * b ^ (l.filter (fun i => !(p i))).length := by
    intro l
    induction l with
    | nil => simp
    | cons x t ih =>
      rw [List.map_cons, List.foldl_cons, Nat.one_mul, hfold, ih]
      cases hpx : p x
      · simp only [hpx, ite_false, Bool.false_eq_true, List.filter_cons, Bool.not_false, ite_true,
          List.length_cons, Nat.pow_succ]
        -- b * (a ^ k * b ^ j) = a ^ k * (b ^ j * b)
        rw [Nat.mul_left_comm, Nat.mul_comm b]
      · simp only [hpx, ite_true, List.filter_cons, Bool.not_true, Bool.false_eq_true, ite_false,
          List.length_cons, Nat.pow_succ]
        rw [← Nat.mul_assoc, Nat.mul_comm a]
  exact hgen (List.finRange m)

-- ============================================================================
-- SECTION 5: PERMUTATIONS, SWAP SYMMETRY, AND ROW SPECIFICATIONS
-- ============================================================================

def isInjB (n : Nat) (f : Fin n → Fin n) : Bool :=
  (List.finRange n).all (fun i => (List.finRange n).all (fun j => !(f i == f j) || (i == j)))

theorem isInjB_iff {n : Nat} (f : Fin n → Fin n) :
    isInjB n f = true ↔ ∀ i j : Fin n, f i = f j → i = j := by
  simp only [isInjB, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', beq_fin_eq]
  constructor
  · intro h i j hf
    cases h' : h i j with
    | inl hne =>
      have : (f i == f j) = true := (beq_fin_eq ..).mpr hf
      rw [this] at hne; cases hne
    | inr hij => exact hij
  · intro h i j
    by_cases hf : f i = f j
    · exact Or.inr (h i j hf)
    · exact Or.inl (beq_fin_false_of_ne hf)

def allFuncs (m n : Nat) : List (Fin m → Fin n) :=
  allMaps (List.finRange n) m

def allPerms (n : Nat) : List (Fin n → Fin n) :=
  (allFuncs n n).filter (isInjB n)

def swapVal {n : Nat} (u v x : Fin n) : Fin n :=
  if x == u then v else if x == v then u else x

theorem swapVal_invol {n : Nat} (u v x : Fin n) : swapVal u v (swapVal u v x) = x := by
  by_cases hxu : x = u
  · subst hxu
    by_cases huv : x = v
    · subst huv; simp [swapVal]
    · simp [swapVal, beq_fin_false_of_ne (Ne.symm huv)]
  · by_cases hxv : x = v
    · subst hxv; simp [swapVal, beq_fin_false_of_ne hxu]
    · simp [swapVal, beq_fin_false_of_ne hxu, beq_fin_false_of_ne hxv]

theorem swapVal_inj {n : Nat} (u v : Fin n) {x y : Fin n} (h : swapVal u v x = swapVal u v y) :
    x = y := by
  have h' := congrArg (swapVal u v) h
  rwa [swapVal_invol, swapVal_invol] at h'

theorem isInjB_swapVal {n : Nat} (u v : Fin n) : isInjB n (swapVal u v) = true :=
  (isInjB_iff _).mpr (fun _ _ h => swapVal_inj u v h)

theorem isInjB_comp_swapVal {n : Nat} (u v : Fin n) {f : Fin n → Fin n} (hf : isInjB n f = true) :
    isInjB n (fun i => swapVal u v (f i)) = true :=
  (isInjB_iff _).mpr (fun i j h => (isInjB_iff f).mp hf i j (swapVal_inj u v h))

theorem mem_allPerms_iff {n : Nat} (f : Fin n → Fin n) :
    f ∈ allPerms n ↔ isInjB n f = true := by
  simp [allPerms, allFuncs, allMaps_complete (List.finRange n) List.mem_finRange]

theorem allPerms_nodup (n : Nat) : (allPerms n).Nodup :=
  (allMaps_nodup (List.finRange n) (List.nodup_finRange n) n).filter _

-- Symmetry of permutation value counts via left-composition with `swapVal`!
theorem perm_filter_length_eq {n : Nat} (j v₁ v₂ : Fin n) :
    ((allPerms n).filter (fun π => π j == v₁)).length =
    ((allPerms n).filter (fun π => π j == v₂)).length := by
  let l₁ := (allPerms n).filter (fun π => π j == v₁)
  let l₂ := (allPerms n).filter (fun π => π j == v₂)
  let Φ : (Fin n → Fin n) → (Fin n → Fin n) := fun π i => swapVal v₁ v₂ (π i)
  have hΦ_inj : ∀ a b, Φ a = Φ b → a = b := fun a b h => by
    funext i; exact swapVal_inj v₁ v₂ (congrFun h i)
  have h12 : ∀ π ∈ l₁, Φ π ∈ l₂ := by
    intro π hπ
    have ⟨hmem, hval⟩ := List.mem_filter.mp hπ
    have hpj : π j = v₁ := (beq_fin_eq ..).mp hval
    refine List.mem_filter.mpr ⟨(mem_allPerms_iff _).mpr (isInjB_comp_swapVal v₁ v₂ ((mem_allPerms_iff π).mp hmem)), ?_⟩
    simp [Φ, hpj, swapVal]
  have h21 : ∀ π ∈ l₂, Φ π ∈ l₁ := by
    intro π hπ
    have ⟨hmem, hval⟩ := List.mem_filter.mp hπ
    have hpj : π j = v₂ := (beq_fin_eq ..).mp hval
    refine List.mem_filter.mpr ⟨(mem_allPerms_iff _).mpr (isInjB_comp_swapVal v₁ v₂ ((mem_allPerms_iff π).mp hmem)), ?_⟩
    by_cases hv : v₁ = v₂
    · subst hv; simp [Φ, hpj, swapVal]
    · simp [Φ, hpj, swapVal]
  classical
  have hnd1 : l₁.Nodup := (allPerms_nodup n).filter _
  have hnd2 : l₂.Nodup := (allPerms_nodup n).filter _
  have hle1 : l₁.length ≤ l₂.length := by
    have hndm : (l₁.map Φ).Nodup := nodup_map_of_inj hnd1 (fun a _ b _ h => hΦ_inj a b h)
    have hsub : ∀ x ∈ l₁.map Φ, x ∈ l₂ := fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h12 a ha
    have h := nodup_length_le_of_subset (l₁.map Φ) l₂ hndm hsub
    simpa using h
  have hle2 : l₂.length ≤ l₁.length := by
    have hndm : (l₂.map Φ).Nodup := nodup_map_of_inj hnd2 (fun a _ b _ h => hΦ_inj a b h)
    have hsub : ∀ x ∈ l₂.map Φ, x ∈ l₁ := fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h21 a ha
    have h := nodup_length_le_of_subset (l₂.map Φ) l₁ hndm hsub
    simpa using h
  show l₁.length = l₂.length
  omega

theorem list_partition_fin_length {α : Type} {n : Nat} (l : List α) (g : α → Fin n) :
    ((List.finRange n).map (fun v => (l.filter (fun x => g x == v)).length)).sum = l.length := by
  induction l with
  | nil =>
    have h0 : ∀ t : List (Fin n), (t.map (fun _ => (0 : Nat))).sum = 0 := by
      intro t; induction t with | nil => rfl | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, Nat.zero_add]
    simpa only [List.filter_nil, List.length_nil] using h0 (List.finRange n)
  | cons a t ih =>
    have hstep : ∀ l' : List (Fin n), l'.Nodup → g a ∈ l' →
        (l'.map (fun v => ((a :: t).filter (fun x => g x == v)).length)).sum =
        (l'.map (fun v => (t.filter (fun x => g x == v)).length)).sum + 1 := by
      intro l' hnd hmem
      induction l' with
      | nil => cases hmem
      | cons v vs ihv =>
        have ⟨hnv, hndvs⟩ := List.nodup_cons.mp hnd
        cases List.mem_cons.mp hmem with
        | inl heq =>
          have hga : (g a == v) = true := (beq_fin_eq ..).mpr heq
          have hsame : vs.map (fun w => ((a :: t).filter (fun x => g x == w)).length) =
                       vs.map (fun w => (t.filter (fun x => g x == w)).length) := by
            apply List.map_congr_left
            intro w hw
            have hne : g a ≠ w := fun h => hnv (heq ▸ h ▸ hw)
            simp only [List.filter_cons, beq_fin_false_of_ne hne, Bool.false_eq_true, ite_false]
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hsame,
              List.filter_cons, hga]
          simp only [ite_true, List.length_cons]
          omega
        | inr hrest =>
          have hne : g a ≠ v := fun h => hnv (h ▸ hrest)
          have hga : (g a == v) = false := beq_fin_false_of_ne hne
          have iht' := ihv hndvs hrest
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.filter_cons, hga]
          simp only [Bool.false_eq_true, ite_false]
          omega
    rw [hstep (List.finRange n) (List.nodup_finRange n) (List.mem_finRange _), ih, List.length_cons]

def permSlotCount (n : Nat) (hn : n > 0) : Nat :=
  ((allPerms n).filter (fun π => π ⟨0, hn⟩ == ⟨0, hn⟩)).length

theorem perm_slot_count_eq {n : Nat} (hn : n > 0) (j v : Fin n) :
    ((allPerms n).filter (fun π => π j == v)).length = permSlotCount n hn := by
  have hv : ((allPerms n).filter (fun π => π j == v)).length =
            ((allPerms n).filter (fun π => π j == ⟨0, hn⟩)).length :=
    perm_filter_length_eq j v ⟨0, hn⟩
  rw [hv]
  let z : Fin n := ⟨0, hn⟩
  let l₁ := (allPerms n).filter (fun π => π j == z)
  let l₂ := (allPerms n).filter (fun π => π z == z)
  let Ψ : (Fin n → Fin n) → (Fin n → Fin n) := fun π i => π (swapVal j z i)
  have hΨ_inj : ∀ a b, Ψ a = Ψ b → a = b := fun a b h => by
    funext i
    have hi := congrFun h (swapVal j z i)
    simpa [Ψ, swapVal_invol] using hi
  have hΨ_perm : ∀ π, isInjB n π = true → isInjB n (Ψ π) = true := fun π hπ =>
    (isInjB_iff _).mpr (fun a b hab => swapVal_inj j z ((isInjB_iff π).mp hπ _ _ hab))
  have h12 : ∀ π ∈ l₁, Ψ π ∈ l₂ := by
    intro π hπ
    have ⟨hm, hv'⟩ := List.mem_filter.mp hπ
    have hpj : π j = z := (beq_fin_eq ..).mp hv'
    refine List.mem_filter.mpr ⟨(mem_allPerms_iff _).mpr (hΨ_perm π ((mem_allPerms_iff π).mp hm)), ?_⟩
    by_cases hjz : j = z
    · subst hjz; simp [Ψ, swapVal, hpj]
    · have hsw : swapVal j z z = j := by simp [swapVal, beq_fin_false_of_ne (Ne.symm hjz)]
      show (π (swapVal j z z) == z) = true
      rw [hsw, hpj]; simp
  have h21 : ∀ π ∈ l₂, Ψ π ∈ l₁ := by
    intro π hπ
    have ⟨hm, hv'⟩ := List.mem_filter.mp hπ
    have hpz : π z = z := (beq_fin_eq ..).mp hv'
    refine List.mem_filter.mpr ⟨(mem_allPerms_iff _).mpr (hΨ_perm π ((mem_allPerms_iff π).mp hm)), ?_⟩
    simp [Ψ, swapVal, hpz]
  classical
  have hnd1 : l₁.Nodup := (allPerms_nodup n).filter _
  have hnd2 : l₂.Nodup := (allPerms_nodup n).filter _
  have hle1 : l₁.length ≤ l₂.length := by
    have hnd := nodup_map_of_inj hnd1 (fun a _ b _ h => hΨ_inj a b h)
    have h := nodup_length_le_of_subset (l₁.map Ψ) l₂ hnd (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h12 a ha)
    simpa using h
  have hle2 : l₂.length ≤ l₁.length := by
    have hnd := nodup_map_of_inj hnd2 (fun a _ b _ h => hΨ_inj a b h)
    have h := nodup_length_le_of_subset (l₂.map Ψ) l₁ hnd (fun x hx => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx; exact h21 a ha)
    simpa using h
  show l₁.length = l₂.length
  omega

theorem allPerms_length_eq_mul {n : Nat} (hn : n > 0) :
    (allPerms n).length = n * permSlotCount n hn := by
  have hpart := list_partition_fin_length (allPerms n) (fun π => π ⟨0, hn⟩)
  have hconst : (List.finRange n).map (fun v => ((allPerms n).filter (fun π => π ⟨0, hn⟩ == v)).length) =
      (List.finRange n).map (fun _ => permSlotCount n hn) := by
    apply List.map_congr_left
    intro v _; exact perm_slot_count_eq hn ⟨0, hn⟩ v
  rw [hconst, list_sum_map_const, List.length_finRange] at hpart
  exact hpart.symm

theorem permSlotCount_pos {n : Nat} (hn : n > 0) : 0 < permSlotCount n hn := by
  have hid : (fun x : Fin n => x) ∈ (allPerms n).filter (fun π => π ⟨0, hn⟩ == ⟨0, hn⟩) := by
    refine List.mem_filter.mpr ⟨(mem_allPerms_iff _).mpr ((isInjB_iff _).mpr (fun _ _ h => h)), ?_⟩
    simp
  exact List.length_pos_of_mem hid


-- ============================================================================
-- SECTION 6: RECTANGULAR GRID, CYCLIC ARITHMETIC, AND TRANSVERSAL CIRCULANT
-- ============================================================================

def rectIdx {m r : Nat} (i : Fin m) (c : Fin r) : Fin (m * r) :=
  ⟨i.val * r + c.val, by
    have hi : i.val + 1 ≤ m := i.isLt
    have hc : c.val < r := c.isLt
    have hmul : (i.val + 1) * r ≤ m * r := Nat.mul_le_mul_right r hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

theorem rectIdx_inj {m r : Nat} {i₁ i₂ : Fin m} {c₁ c₂ : Fin r}
    (h : rectIdx i₁ c₁ = rectIdx i₂ c₂) : i₁ = i₂ ∧ c₁ = c₂ := by
  have hv : i₁.val * r + c₁.val = i₂.val * r + c₂.val := congrArg Fin.val h
  have hr : r > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c₁.isLt
  have hdiv1 : (i₁.val * r + c₁.val) / r = i₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c₁.isLt, Nat.add_zero]
  have hdiv2 : (i₂.val * r + c₂.val) / r = i₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c₂.isLt, Nat.add_zero]
  have hmod1 : (i₁.val * r + c₁.val) % r = c₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c₁.isLt]
  have hmod2 : (i₂.val * r + c₂.val) % r = c₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c₂.isLt]
  exact ⟨Fin.ext (by rw [← hdiv1, hv, hdiv2]), Fin.ext (by rw [← hmod1, hv, hmod2])⟩

theorem rectIdx_decomp {m r : Nat} (hr : r > 0) (e : Fin (m * r)) :
    e = rectIdx ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
                ⟨e.val % r, Nat.mod_lt e.val hr⟩ := by
  apply Fin.ext
  show e.val = (e.val / r) * r + e.val % r
  have := Nat.div_add_mod e.val r
  rw [Nat.mul_comm] at this
  exact this.symm

def rectRowSubset {m r : Nat} (i : Fin m) : Subset (m * r) :=
  fun e => if _ : r > 0 then (e.val / r) == i.val else false

theorem rectRowSubset_rectIdx {m r : Nat} (i₁ i₂ : Fin m) (c : Fin r) :
    rectRowSubset i₁ (rectIdx i₂ c) = (i₂ == i₁) := by
  have hr : r > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i₂.val * r + c.val) / r = i₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  simp only [rectRowSubset, rectIdx, hr, dite_true, hdiv]
  by_cases h : i₂ = i₁
  · subst h; simp
  · have hne : i₂.val ≠ i₁.val := fun hv => h (Fin.ext hv)
    have hf1 : (i₂.val == i₁.val) = false := by
      cases h' : (i₂.val == i₁.val)
      · rfl
      · exact absurd (eq_of_beq h') hne
    rw [hf1, beq_fin_false_of_ne h]

-- Cyclic arithmetic on `Fin m`
def cycAdd {m : Nat} (hm : m > 0) (j : Fin m) (s : Nat) : Fin m :=
  ⟨(j.val + s) % m, Nat.mod_lt _ hm⟩

def cycSub {m : Nat} (i j : Fin m) : Nat :=
  (i.val + m - j.val) % m

theorem cycSub_lt {m : Nat} (hm : m > 0) (i j : Fin m) : cycSub i j < m :=
  Nat.mod_lt _ hm

theorem cycAdd_eq_iff {m : Nat} (hm : m > 0) (j i : Fin m) (s : Nat) (hs : s < m) :
    cycAdd hm j s = i ↔ cycSub i j = s := by
  have hj := j.isLt
  have hi := i.isLt
  constructor
  · intro h
    have hv : (j.val + s) % m = i.val := congrArg Fin.val h
    simp only [cycSub]
    by_cases hlt : j.val + s < m
    · rw [Nat.mod_eq_of_lt hlt] at hv
      have : i.val + m - j.val = s + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
    · have hsub : (j.val + s) % m = j.val + s - m := by
        have h1 : j.val + s = (j.val + s - m) + m := by omega
        calc (j.val + s) % m = ((j.val + s - m) + m) % m := by rw [← h1]
          _ = (j.val + s - m) % m := Nat.add_mod_right _ m
          _ = j.val + s - m := Nat.mod_eq_of_lt (by omega)
      rw [hsub] at hv
      have : i.val + m - j.val = s := by omega
      rw [this, Nat.mod_eq_of_lt hs]
  · intro h
    apply Fin.ext
    show (j.val + s) % m = i.val
    simp only [cycSub] at h
    by_cases hge : j.val ≤ i.val
    · have h1 : i.val + m - j.val = (i.val - j.val) + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
      have h2 : j.val + s = i.val := by omega
      rw [h2, Nat.mod_eq_of_lt hi]
    · rw [Nat.mod_eq_of_lt (by omega)] at h
      have h2 : j.val + s = i.val + m := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycSub_cycAdd {m : Nat} (hm : m > 0) (j : Fin m) (s : Nat) (hs : s < m) :
    cycSub (cycAdd hm j s) j = s :=
  (cycAdd_eq_iff hm j (cycAdd hm j s) s hs).mp rfl

theorem cycAdd_cycSub {m : Nat} (hm : m > 0) (i j : Fin m) :
    cycAdd hm j (cycSub i j) = i :=
  (cycAdd_eq_iff hm j i (cycSub i j) (cycSub_lt hm i j)).mpr rfl

theorem cycAdd_add {m : Nat} (hm : m > 0) (j : Fin m) (a b : Nat) :
    cycAdd hm (cycAdd hm j a) b = cycAdd hm j (a + b) := by
  apply Fin.ext
  show ((j.val + a) % m + b) % m = (j.val + (a + b)) % m
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem cycAdd_zero {m : Nat} (hm : m > 0) (j : Fin m) :
    cycAdd hm j 0 = j := by
  apply Fin.ext; show (j.val + 0) % m = j.val
  rw [Nat.add_zero, Nat.mod_eq_of_lt j.isLt]

theorem cycAdd_mod_self {m : Nat} (hm : m > 0) (j : Fin m) :
    cycAdd hm j m = j := by
  apply Fin.ext; show (j.val + m) % m = j.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

theorem cycAdd_inj_left {m : Nat} (hm : m > 0) {j₁ j₂ : Fin m} {s : Nat}
    (h : cycAdd hm j₁ s = cycAdd hm j₂ s) : j₁ = j₂ := by
  let t := (m - s % m) % m
  have h1 := congrArg (fun x => cycAdd hm x t) h
  have hcancel : ∀ x : Fin m, cycAdd hm (cycAdd hm x s) t = x := fun x => by
    apply Fin.ext
    show ((x.val + s) % m + t) % m = x.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hsm : s % m < m := Nat.mod_lt s hm
    have hst : (s + t) % m = 0 := by
      rw [Nat.add_mod]
      dsimp only [t]
      rw [Nat.mod_mod]
      by_cases hs0 : s % m = 0
      · rw [hs0, Nat.sub_zero, Nat.mod_self, Nat.zero_add, Nat.zero_mod]
      · have hlt : m - s % m < m := by omega
        have hsum : s % m + (m - s % m) = m := by omega
        rw [Nat.mod_eq_of_lt hlt, hsum, Nat.mod_self]
    rw [Nat.add_mod, hst, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]
  rwa [hcancel j₁, hcancel j₂] at h1

theorem cycSub_inj_right {m : Nat} (hm : m > 0) {i j₁ j₂ : Fin m}
    (h : cycSub i j₁ = cycSub i j₂) : j₁ = j₂ := by
  have h1 := cycAdd_cycSub hm i j₁
  have h2 := cycAdd_cycSub hm i j₂
  rw [h] at h1
  exact cycAdd_inj_left hm (h1.trans h2.symm)

theorem cycSub_cycAdd_step {m : Nat} (hm : m > 0) (i j : Fin m) (a : Nat) (ha : a ≤ m) :
    cycSub i (cycAdd hm j a) = (cycSub i j + (m - a)) % m := by
  have hd : cycSub i j < m := cycSub_lt hm i j
  have h1 : cycAdd hm (cycAdd hm j a) ((cycSub i j + (m - a)) % m) = i := by
    apply Fin.ext
    show ((j.val + a) % m + (cycSub i j + (m - a)) % m) % m = i.val
    rw [← Nat.add_mod]
    have hsum : j.val + a + (cycSub i j + (m - a)) = (j.val + cycSub i j) + m := by omega
    rw [hsum, Nat.add_mod_right]
    exact congrArg Fin.val (cycAdd_cycSub hm i j)
  exact (cycAdd_eq_iff hm (cycAdd hm j a) i _ (Nat.mod_lt _ hm)).mp h1

def inInt (m k : Nat) (j i : Fin m) : Bool :=
  decide (cycSub i j < k)

theorem inInt_iff {m k : Nat} (j i : Fin m) :
    inInt m k j i = true ↔ cycSub i j < k := by
  simp [inInt]

def circCol {m r : Nat} (p : Fin m → Fin r → Fin r) (j : Fin m) : Subset (m * r) :=
  fun e =>
    if hr : r > 0 then
      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      if hd : cycSub i j < r then
        p i ⟨cycSub i j, hd⟩ == c
      else false
    else false

theorem circCol_rectIdx {m r : Nat} (p : Fin m → Fin r → Fin r) (j i : Fin m) (c : Fin r) :
    circCol p j (rectIdx i c) =
      if hd : cycSub i j < r then p i ⟨cycSub i j, hd⟩ == c else false := by
  have hr : r > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r + c.val) / r = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r + c.val) % r = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [circCol, rectIdx, hr, dite_true]
  have hi : (⟨(i.val * r + c.val) / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ (rectIdx i c).isLt)⟩ : Fin m) = i :=
    Fin.ext hdiv
  simp only [hi, hmod]

theorem subCard_circCol {m r : Nat} (hr : r > 0) (hrm : r ≤ m)
    (p : Fin m → Fin r → Fin r) (j : Fin m) :
    subCard (circCol p j) = r := by
  have hm : m > 0 := by omega
  let l := (List.finRange (m * r)).filter (circCol p j)
  let f : Fin r → Fin (m * r) := fun s => rectIdx (cycAdd hm j s.val) (p (cycAdd hm j s.val) s)
  let img := (List.finRange r).map f
  have hnd_l : l.Nodup := (List.nodup_finRange _).filter _
  have hnd_img : img.Nodup := nodup_map_of_inj (List.nodup_finRange r) (fun a _ b _ hab => by
    have hrow := (rectIdx_inj hab).1
    have h1 := cycSub_cycAdd hm j a.val (by omega)
    have h2 := cycSub_cycAdd hm j b.val (by omega)
    rw [hrow] at h1
    exact Fin.ext (h1.symm.trans h2))
  have hsub1 : ∀ x ∈ l, x ∈ img := by
    intro x hx
    have hcc := (List.mem_filter.mp hx).2
    let i : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let c : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx i c := rectIdx_decomp hr x
    rw [hx_eq, circCol_rectIdx] at hcc
    by_cases hd : cycSub i j < r
    · simp only [hd, dite_true] at hcc
      have hpc : p i ⟨cycSub i j, hd⟩ = c := (beq_fin_eq ..).mp hcc
      let s : Fin r := ⟨cycSub i j, hd⟩
      have hi_eq : cycAdd hm j s.val = i := cycAdd_cycSub hm i j
      refine List.mem_map.mpr ⟨s, List.mem_finRange s, ?_⟩
      dsimp only [f]
      rw [hi_eq, hpc, ← hx_eq]
    · simp [hd] at hcc
  have hsub2 : ∀ x ∈ img, x ∈ l := by
    intro x hx
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    dsimp only [f]
    rw [circCol_rectIdx]
    have hcs : cycSub (cycAdd hm j s.val) j = s.val := cycSub_cycAdd hm j s.val (by omega)
    have hd : cycSub (cycAdd hm j s.val) j < r := by rw [hcs]; exact s.isLt
    simp only [hd, dite_true]
    have hfin : (⟨cycSub (cycAdd hm j s.val) j, hd⟩ : Fin r) = s := Fin.ext hcs
    rw [hfin]; simp
  have hle1 := nodup_length_le_of_subset l img hnd_l hsub1
  have hle2 := nodup_length_le_of_subset img l hnd_img hsub2
  have himg : img.length = r := by simp [img]
  show l.length = r
  omega

-- Transversal matroid definition: bases are `r`-subsets admitting a system of distinct
-- representatives for a family `A : Fin r → Subset N`.
def Matroid.isTransversal {N r : Nat} (T : Matroid N r) : Prop :=
  ∃ A : Fin r → Subset N, ∀ B : Subset N,
    T.isBasis B ↔
      subCard B = r ∧
      ∃ φ : Fin r → Fin N,
        (∀ a b, φ a = φ b → a = b) ∧
        (∀ t, B (φ t) = true ∧ A t (φ t) = true)

-- Helper: any injective map `Fin r → Fin r` is bijective!
theorem isBijective_of_inj_fin {r : Nat} {f : Fin r → Fin r}
    (hinj : ∀ a b : Fin r, f a = f b → a = b) : IsBijective f := by
  refine ⟨hinj, ?_⟩
  intro y
  let img := (List.finRange r).map f
  have hnd : img.Nodup := nodup_map_of_inj (List.nodup_finRange r) (fun a _ b _ h => hinj a b h)
  have hy : y ∈ img :=
    Classical.byContradiction fun hny => by
      have hle := nodup_length_le_of_subset (y :: img) (List.finRange r)
        (List.nodup_cons.mpr ⟨hny, hnd⟩) (fun _ _ => List.mem_finRange _)
      have h1 : (y :: img).length = r + 1 := by simp [img]
      have h2 : (List.finRange r).length = r := List.length_finRange
      omega
  obtain ⟨x, _, hxy⟩ := List.mem_map.mp hy
  exact ⟨x, hxy⟩

-- THEOREM 2a: Any transversal matroid T of rank r on m ≥ r disjoint bases
-- admits a decomposition into m disjoint bases respecting ANY shifted r-regular circulant!
theorem rota_transversal_circulant {m r : Nat} (hr : r ≥ 1) (hrm : r ≤ m)
    (T : Matroid (m * r) r) (htrans : T.isTransversal)
    (hrows : ∀ i : Fin m, T.isBasis (rectRowSubset i)) (shift : Nat) :
    ∃ p : Fin m → Fin r → Fin r,
      (∀ i : Fin m, IsBijective (p i)) ∧
      (∀ j : Fin m, T.isBasis (circCol p (cycAdd (by omega) j shift))) := by
  have hm : m > 0 := by omega
  obtain ⟨A, hA⟩ := htrans
  have hrow_match : ∀ i : Fin m, ∃ ψ : Fin r → Fin r,
      (∀ a b, ψ a = ψ b → a = b) ∧ (∀ t, A t (rectIdx i (ψ t)) = true) := by
    intro i
    obtain ⟨_, φ, hφ_inj, hφ_mem⟩ := (hA (rectRowSubset i)).mp (hrows i)
    let ψ : Fin r → Fin r := fun t => ⟨(φ t).val % r, Nat.mod_lt _ (by omega)⟩
    have hrow_eq : ∀ t, (φ t).val / r = i.val := fun t => by
      have hmem := (hφ_mem t).1
      simp only [rectRowSubset, show r > 0 by omega, dite_true] at hmem
      exact eq_of_beq hmem
    have hφ_rect : ∀ t, φ t = rectIdx i (ψ t) := fun t => by
      apply Fin.ext
      show (φ t).val = i.val * r + (φ t).val % r
      rw [← hrow_eq t]
      have := Nat.div_add_mod (φ t).val r
      rw [Nat.mul_comm] at this
      exact this.symm
    refine ⟨ψ, ?_, ?_⟩
    · intro a b hab
      apply hφ_inj a b
      rw [hφ_rect a, hφ_rect b, hab]
    · intro t
      rw [← hφ_rect t]
      exact (hφ_mem t).2
  let p : Fin m → Fin r → Fin r := fun i => Classical.choose (hrow_match i)
  refine ⟨p, ?_, ?_⟩
  · intro i
    exact isBijective_of_inj_fin (Classical.choose_spec (hrow_match i)).1
  · intro j
    let j' := cycAdd hm j shift
    rw [hA (circCol p j')]
    refine ⟨subCard_circCol (by omega) hrm p j', ?_⟩
    let φ : Fin r → Fin (m * r) := fun t => rectIdx (cycAdd hm j' t.val) (p (cycAdd hm j' t.val) t)
    refine ⟨φ, ?_, ?_⟩
    · intro a b hab
      have hrow := (rectIdx_inj hab).1
      have h1 := cycSub_cycAdd hm j' a.val (by omega)
      have h2 := cycSub_cycAdd hm j' b.val (by omega)
      rw [hrow] at h1
      exact Fin.ext (h1.symm.trans h2)
    · intro t
      constructor
      · dsimp only [φ]
        rw [circCol_rectIdx]
        have hcs : cycSub (cycAdd hm j' t.val) j' = t.val := cycSub_cycAdd hm j' t.val (by omega)
        have hd : cycSub (cycAdd hm j' t.val) j' < r := by rw [hcs]; exact t.isLt
        simp only [hd, dite_true]
        have hfin : (⟨cycSub (cycAdd hm j' t.val) j', hd⟩ : Fin r) = t := Fin.ext hcs
        rw [hfin]; simp
      · exact (Classical.choose_spec (hrow_match (cycAdd hm j' t.val))).2 t

-- ============================================================================
-- SECTION 7: RECTANGULAR SPECS, CIRCULANT DOUBLE-COUNTING, AND `F_cyc*` PACKING
-- ============================================================================

abbrev RectSpec (m r : Nat) := Fin m → Option (Fin r)

def rectSpecToSub {m r : Nat} (s : RectSpec m r) : Subset (m * r) :=
  fun e =>
    if hr : r > 0 then
      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      match s i with
      | none => false
      | some v => v == c
    else false

theorem rectSpecToSub_rectIdx {m r : Nat} (s : RectSpec m r) (i : Fin m) (c : Fin r) :
    rectSpecToSub s (rectIdx i c) = match s i with | none => false | some v => v == c := by
  have hr : r > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r + c.val) / r = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r + c.val) % r = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [rectSpecToSub, rectIdx, hr, dite_true]
  have hi : (⟨(i.val * r + c.val) / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ (rectIdx i c).isLt)⟩ : Fin m) = i :=
    Fin.ext hdiv
  simp only [hi, hmod]

def rectSpecCard {m r : Nat} (s : RectSpec m r) : Nat :=
  ((List.finRange m).filter (fun i => (s i).isSome)).length

theorem subCard_rectSpecToSub {m r : Nat} (hr : r > 0) (s : RectSpec m r) :
    subCard (rectSpecToSub s) = rectSpecCard s := by
  let l := (List.finRange (m * r)).filter (rectSpecToSub s)
  let rsome := (List.finRange m).filter (fun i => (s i).isSome)
  let img := rsome.map (fun i => match s i with | none => rectIdx i ⟨0, hr⟩ | some v => rectIdx i v)
  have hnd_l : l.Nodup := (List.nodup_finRange _).filter _
  have hnd_r : rsome.Nodup := (List.nodup_finRange _).filter _
  have hnd_img : img.Nodup := nodup_map_of_inj hnd_r (fun a ha b hb hab => by
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    cases hsa : s a with
    | none => simp [hsa] at ha'
    | some va =>
      cases hsb : s b with
      | none => simp [hsb] at hb'
      | some vb =>
        simp only [hsa, hsb] at hab
        exact (rectIdx_inj hab).1)
  have hsub1 : ∀ x ∈ l, x ∈ img := by
    intro x hx
    have hsp := (List.mem_filter.mp hx).2
    let i : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let c : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx i c := rectIdx_decomp hr x
    rw [hx_eq, rectSpecToSub_rectIdx] at hsp
    cases hsi : s i with
    | none => simp [hsi] at hsp
    | some v =>
      simp only [hsi] at hsp
      have hvc : v = c := (beq_fin_eq v c).mp hsp
      rw [hx_eq, ← hvc]
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hsi]⟩, ?_⟩
      simp [hsi]
  have hsub2 : ∀ x ∈ img, x ∈ l := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hsi_some := (List.mem_filter.mp hi).2
    cases hsi : s i with
    | none => simp [hsi] at hsi_some
    | some v =>
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      simp only [hsi, rectSpecToSub_rectIdx]; simp
  have hle1 := nodup_length_le_of_subset l img hnd_l hsub1
  have hle2 := nodup_length_le_of_subset img l hnd_img hsub2
  have himg : img.length = rsome.length := List.length_map ..
  show l.length = rsome.length
  omega

theorem rectSpecToSub_inj {m r : Nat} {s₁ s₂ : RectSpec m r}
    (h : rectSpecToSub s₁ = rectSpecToSub s₂) : s₁ = s₂ := by
  funext i
  cases h1 : s₁ i with
  | none =>
    cases h2 : s₂ i with
    | none => rfl
    | some v =>
      have hv := congrFun h (rectIdx i v)
      simp [rectSpecToSub_rectIdx, h1, h2] at hv
  | some v₁ =>
    have hv := congrFun h (rectIdx i v₁)
    simp only [rectSpecToSub_rectIdx, h1, beq_self_eq_true] at hv
    cases h2 : s₂ i with
    | none => simp [h2] at hv
    | some v₂ =>
      simp only [h2] at hv
      have heq : v₂ = v₁ := (beq_fin_eq v₂ v₁).mp hv.symm
      rw [heq]

def specInCol {m r : Nat} (s : RectSpec m r) (j : Fin m) : Bool :=
  (List.finRange m).all (fun i => match s i with | none => true | some _ => inInt m r j i)

def Ncirc {m r : Nat} (s : RectSpec m r) : Nat :=
  ((List.finRange m).filter (specInCol s)).length

theorem specInCol_iff {m r : Nat} (s : RectSpec m r) (j : Fin m) :
    specInCol s j = true ↔ ∀ i : Fin m, (s i).isSome = true → cycSub i j < r := by
  simp only [specInCol, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i hi
    cases hsi : s i with
    | none => simp [hsi] at hi
    | some v =>
      have h1 := h i; simp only [hsi, inInt_iff] at h1; exact h1
  · intro h i
    cases hsi : s i with
    | none => rfl
    | some v => exact (inInt_iff j i).mpr (h i (by simp [hsi]))

theorem exists_rectSpec_of_sub_circCol {m r : Nat} (hr : r > 0)
    {p : Fin m → Fin r → Fin r} {j : Fin m} {C : Subset (m * r)}
    (hsub : isSub C (circCol p j)) :
    ∃ s : RectSpec m r, rectSpecToSub s = C ∧ specInCol s j = true := by
  let s : RectSpec m r := fun i =>
    if hd : cycSub i j < r then
      if C (rectIdx i (p i ⟨cycSub i j, hd⟩)) then some (p i ⟨cycSub i j, hd⟩) else none
    else none
  refine ⟨s, ?_, ?_⟩
  · funext e
    let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
    let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
    have he : e = rectIdx i c := rectIdx_decomp hr e
    rw [he, rectSpecToSub_rectIdx]
    dsimp only [s]
    by_cases hd : cycSub i j < r
    · simp only [hd, dite_true]
      cases hci : C (rectIdx i (p i ⟨cycSub i j, hd⟩))
      · simp only [Bool.false_eq_true, ite_false]
        cases hcc : C (rectIdx i c)
        · rfl
        · exfalso
          have hcol := hsub (rectIdx i c) hcc
          rw [circCol_rectIdx] at hcol
          simp only [hd, dite_true] at hcol
          have hpc : p i ⟨cycSub i j, hd⟩ = c := (beq_fin_eq ..).mp hcol
          rw [hpc, hcc] at hci; cases hci
      · simp only [ite_true]
        by_cases hpc : p i ⟨cycSub i j, hd⟩ = c
        · rw [← hpc]; simp [hci]
        · simp only [beq_fin_false_of_ne hpc]
          cases hcc : C (rectIdx i c)
          · rfl
          · exfalso
            have hcol := hsub (rectIdx i c) hcc
            rw [circCol_rectIdx] at hcol
            simp only [hd, dite_true] at hcol
            exact hpc ((beq_fin_eq ..).mp hcol)
    · simp only [hd, dite_false]
      cases hcc : C (rectIdx i c)
      · rfl
      · exfalso
        have hcol := hsub (rectIdx i c) hcc
        rw [circCol_rectIdx] at hcol
        simp [hd] at hcol
  · rw [specInCol_iff]
    intro i hi
    dsimp only [s] at hi
    by_cases hd : cycSub i j < r
    · exact hd
    · simp [hd] at hi

theorem isSub_rectSpec_circCol_iff {m r : Nat} (hr : r > 0) (s : RectSpec m r)
    (p : Fin m → Fin r → Fin r) (j : Fin m) (hin : specInCol s j = true) :
    isSub (rectSpecToSub s) (circCol p j) ↔
    (List.finRange m).all (fun i =>
      match s i with
      | none => true
      | some v => if hd : cycSub i j < r then p i ⟨cycSub i j, hd⟩ == v else false) = true := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h i
    cases hsi : s i with
    | none => rfl
    | some v =>
      have hd : cycSub i j < r := (specInCol_iff s j).mp hin i (by simp [hsi])
      have h1 : rectSpecToSub s (rectIdx i v) = true := by simp [rectSpecToSub_rectIdx, hsi]
      have h2 := h (rectIdx i v) h1
      rw [circCol_rectIdx] at h2
      simp only [hd, dite_true] at h2 ⊢
      exact h2
  · intro h e he
    let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
    let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
    have hde : e = rectIdx i c := rectIdx_decomp hr e
    rw [hde, rectSpecToSub_rectIdx] at he
    rw [hde, circCol_rectIdx]
    cases hsi : s i with
    | none => simp [hsi] at he
    | some v =>
      simp only [hsi] at he
      have hvc : v = c := (beq_fin_eq v c).mp he
      have hi := h i
      simp only [hsi] at hi
      have hd : cycSub i j < r := (specInCol_iff s j).mp hin i (by simp [hsi])
      simp only [hd, dite_true] at hi ⊢
      rwa [← hvc]

def rectArrs (m r : Nat) : List (Fin m → Fin r → Fin r) :=
  allMaps (allPerms r) m

theorem rectArrs_length {m r : Nat} (hr : r > 0) :
    (rectArrs m r).length = r ^ m * (permSlotCount r hr) ^ m := by
  simp only [rectArrs, allMaps_length, allPerms_length_eq_mul hr, Nat.mul_pow]

theorem count_rectArrs_matching_spec {m r : Nat} (hr : r > 0) (s : RectSpec m r) (j : Fin m)
    (hin : specInCol s j = true) :
    ((rectArrs m r).filter (fun p =>
      (List.finRange m).all (fun i =>
        match s i with
        | none => true
        | some v => if hd : cycSub i j < r then p i ⟨cycSub i j, hd⟩ == v else false))).length =
    r ^ (m - rectSpecCard s) * (permSlotCount r hr) ^ m := by
  let cond : Fin m → (Fin r → Fin r) → Bool := fun i π =>
    match s i with
    | none => true
    | some v => if hd : cycSub i j < r then π ⟨cycSub i j, hd⟩ == v else false
  have h := count_allMaps_filter (allPerms r) m cond
  change ((allMaps (allPerms r) m).filter (fun p => (List.finRange m).all (fun i => cond i (p i)))).length = _
  rw [h]
  have hmap : (List.finRange m).map (fun i => ((allPerms r).filter (cond i)).length) =
      (List.finRange m).map (fun i => if (s i).isSome then permSlotCount r hr else (allPerms r).length) := by
    apply List.map_congr_left
    intro i _
    cases hsi : s i with
    | none =>
      have htr : (allPerms r).filter (cond i) = allPerms r := by
        rw [list_filter_eq_of_pointwise _ _ (fun _ => true) (fun _ _ => by simp [cond, hsi])]; simp
      simp [htr]
    | some v =>
      have hd : cycSub i j < r := (specInCol_iff s j).mp hin i (by simp [hsi])
      have heq : (allPerms r).filter (cond i) = (allPerms r).filter (fun π => π ⟨cycSub i j, hd⟩ == v) :=
        list_filter_eq_of_pointwise _ _ _ (fun _ _ => by simp [cond, hsi, hd])
      simp [heq, perm_slot_count_eq hr ⟨cycSub i j, hd⟩ v]
  rw [hmap, foldl_mul_if, allPerms_length_eq_mul hr, Nat.mul_pow]
  have hcompl := list_filter_compl_add (List.finRange m) (fun i => (s i).isSome)
  rw [List.length_finRange] at hcompl
  have hmiss : ((List.finRange m).filter (fun i => !(s i).isSome)).length = m - rectSpecCard s := by
    simp only [rectSpecCard] at *; omega
  rw [hmiss]
  have hadd : ((List.finRange m).filter (fun i => (s i).isSome)).length + (m - rectSpecCard s) = m := by
    simp only [rectSpecCard] at *; omega
  rw [Nat.mul_left_comm, ← Nat.pow_add, hadd]

-- Enumerate all `RectSpec m r`!
def allOpts (r : Nat) : List (Option (Fin r)) :=
  none :: (List.finRange r).map some

theorem mem_allOpts {r : Nat} (o : Option (Fin r)) : o ∈ allOpts r := by
  cases o with
  | none => exact List.mem_cons_self ..
  | some v => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

theorem allOpts_nodup (r : Nat) : (allOpts r).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, nodup_map_of_inj (List.nodup_finRange r) (fun _ _ _ _ h => Option.some.inj h)⟩
  intro h; obtain ⟨v, _, hv⟩ := List.mem_map.mp h; cases hv

def allRectSpecs (m r : Nat) : List (RectSpec m r) :=
  allMaps (allOpts r) m

theorem allRectSpecs_complete {m r : Nat} (s : RectSpec m r) : s ∈ allRectSpecs m r :=
  allMaps_complete (allOpts r) mem_allOpts m s

theorem allRectSpecs_nodup (m r : Nat) : (allRectSpecs m r).Nodup :=
  allMaps_nodup (allOpts r) (allOpts_nodup r) m

noncomputable def rectCircuits {m r : Nat} (M : Matroid (m * r) r) : List (RectSpec m r) := by
  classical
  exact (allRectSpecs m r).filter (fun s => decide (M.isCircuit (rectSpecToSub s) ∧ Ncirc s > 0))

theorem mem_rectCircuits_iff {m r : Nat} (M : Matroid (m * r) r) (s : RectSpec m r) :
    s ∈ rectCircuits M ↔ M.isCircuit (rectSpecToSub s) ∧ Ncirc s > 0 := by
  classical
  simp [rectCircuits, allRectSpecs_complete]

theorem rectCircuits_nodup {m r : Nat} (M : Matroid (m * r) r) : (rectCircuits M).Nodup := by
  classical
  exact (allRectSpecs_nodup m r).filter _

noncomputable def circBadColCount {m r : Nat} (M : Matroid (m * r) r)
    (p : Fin m → Fin r → Fin r) : Nat := by
  classical
  exact ((List.finRange m).filter (fun j => !decide (M.isBasis (circCol p j)))).length

-- Double-counting upper bound on `∑_{p ∈ rectArrs m r} circBadColCount M p`!
theorem sum_circBadColCount_le {m r : Nat} (hr : r > 0) (hrm : r ≤ m)
    (M : Matroid (m * r) r) :
    ((rectArrs m r).map (circBadColCount M)).sum ≤
      ((rectCircuits M).map (fun s => Ncirc s * r ^ (r - rectSpecCard s))).sum *
        (r ^ (m - r) * (permSlotCount r hr) ^ m) := by
  classical
  have hbad_eq : ∀ p : Fin m → Fin r → Fin r,
      circBadColCount M p = ((List.finRange m).map (fun j => if M.isBasis (circCol p j) then 0 else 1)).sum := by
    intro p
    have haux : ∀ l : List (Fin m),
        (l.filter (fun j => !decide (M.isBasis (circCol p j)))).length =
        (l.map (fun j => if M.isBasis (circCol p j) then 0 else 1)).sum := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih =>
        by_cases hb : M.isBasis (circCol p a)
        · simp [hb, ih]
        · simp [hb, ih]; omega
    exact haux (List.finRange m)
  have h1 : ((rectArrs m r).map (circBadColCount M)).sum =
      ((List.finRange m).map (fun j =>
        ((rectArrs m r).map (fun p => if M.isBasis (circCol p j) then 0 else 1)).sum)).sum := by
    rw [List.map_congr_left (fun p _ => hbad_eq p)]
    exact list_sum_swap (rectArrs m r) (List.finRange m) (fun p j => if M.isBasis (circCol p j) then 0 else 1)
  rw [h1]
  have hcol_le : ∀ j : Fin m,
      ((rectArrs m r).map (fun p => if M.isBasis (circCol p j) then 0 else 1)).sum ≤
      ((rectCircuits M).map (fun s =>
        if specInCol s j then r ^ (r - rectSpecCard s) * (r ^ (m - r) * (permSlotCount r hr) ^ m) else 0)).sum := by
    intro j
    have hpt : ∀ p ∈ rectArrs m r,
        (if M.isBasis (circCol p j) then 0 else 1) ≤
        ((rectCircuits M).map (fun s =>
          if specInCol s j && decide (isSub (rectSpecToSub s) (circCol p j)) then 1 else 0)).sum := by
      intro p _
      by_cases hb : M.isBasis (circCol p j)
      · simp [hb]
      · simp only [hb, ite_false]
        have hnotb : ¬ M.isBasis (circCol p j) := hb
        have hcard : subCard (circCol p j) = r := subCard_circCol hr hrm p j
        have hdep : ¬ M.isIndep (circCol p j) := fun hind => by
          obtain ⟨B, hB, hsub⟩ := hind
          have hBeq : circCol p j = B := eq_of_isSub_of_card_eq hsub (hcard.trans (M.card_eq B hB).symm)
          exact hnotb (hBeq ▸ hB)
        obtain ⟨C, hCcirc, hCsub⟩ := M.exists_circuit_sub_of_dep hdep
        obtain ⟨s, hsEq, hsin⟩ := exists_rectSpec_of_sub_circCol hr hCsub
        have hNpos : Ncirc s > 0 := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange j, hsin⟩)
        have hs_mem : s ∈ rectCircuits M := (mem_rectCircuits_iff M s).mpr ⟨hsEq ▸ hCcirc, hNpos⟩
        have hterm1 : (if specInCol s j && decide (isSub (rectSpecToSub s) (circCol p j)) then 1 else 0) = 1 := by
          have hs_sub : isSub (rectSpecToSub s) (circCol p j) := hsEq ▸ hCsub
          simp [hsin, hs_sub]
        have hsum_pos : ∀ (l : List (RectSpec m r)) (f : RectSpec m r → Nat),
            s ∈ l → f s = 1 → 1 ≤ (l.map f).sum := by
          intro l f hmem hfs
          induction l with
          | nil => cases hmem
          | cons a t ih =>
            cases List.mem_cons.mp hmem with
            | inl h => subst h; simp only [List.map_cons, List.sum_cons, hfs]; omega
            | inr h => simp only [List.map_cons, List.sum_cons]; have := ih h; omega
        exact hsum_pos (rectCircuits M) _ hs_mem hterm1
    have hsum1 := list_sum_map_le (rectArrs m r) _ _ hpt
    rw [list_sum_swap (rectArrs m r) (rectCircuits M)] at hsum1
    refine Nat.le_trans hsum1 ?_
    apply list_sum_map_le
    intro s hs
    cases hsin : specInCol s j
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      have h0 : ∀ l : List (Fin m → Fin r → Fin r), (l.map (fun _ => (0 : Nat))).sum = 0 := by
        intro l; induction l with | nil => rfl | cons _ _ ih => simp [ih]
      rw [h0]; exact Nat.le_refl 0
    · simp only [Bool.true_and, ite_true]
      have hcnt : ((rectArrs m r).map (fun p => if decide (isSub (rectSpecToSub s) (circCol p j)) then 1 else 0)).sum =
          ((rectArrs m r).filter (fun p =>
            (List.finRange m).all (fun i =>
              match s i with
              | none => true
              | some v => if hd : cycSub i j < r then p i ⟨cycSub i j, hd⟩ == v else false))).length := by
        let q : (Fin m → Fin r → Fin r) → Bool := fun p => decide (isSub (rectSpecToSub s) (circCol p j))
        have haux : ∀ l : List (Fin m → Fin r → Fin r),
            (l.map (fun p => if q p then 1 else 0)).sum = (l.filter q).length := by
          intro l; induction l with
          | nil => rfl
          | cons a t ih =>
            cases ha : q a
            · simp [ha, ih]
            · simp [ha, ih, Nat.add_comm]
        change ((rectArrs m r).map (fun p => if q p then 1 else 0)).sum = _
        rw [haux]
        congr 1
        apply list_filter_eq_of_pointwise
        intro p _
        dsimp only [q]
        by_cases hp : isSub (rectSpecToSub s) (circCol p j)
        · simp [hp, (isSub_rectSpec_circCol_iff hr s p j hsin).mp hp]
        · have hf : ((List.finRange m).all (fun i =>
              match s i with
              | none => true
              | some v => if hd : cycSub i j < r then p i ⟨cycSub i j, hd⟩ == v else false)) = false := by
            cases h' : (List.finRange m).all _
            · rfl
            · exact absurd ((isSub_rectSpec_circCol_iff hr s p j hsin).mpr h') hp
          simp [hp, hf]
      rw [hcnt, count_rectArrs_matching_spec hr s j hsin]
      have hk_le_r : rectSpecCard s ≤ r := by
        let lsome := (List.finRange m).filter (fun i => (s i).isSome)
        let f : Fin m → Nat := fun i => cycSub i j
        have hnd : (lsome.map f).Nodup :=
          nodup_map_of_inj ((List.nodup_finRange m).filter _) (fun a _ b _ hab => by
            have h1 := cycAdd_cycSub (by omega : m > 0) a j
            have h2 := cycAdd_cycSub (by omega : m > 0) b j
            dsimp only [f] at hab
            rw [← h1, ← h2, hab])
        have hsub : ∀ x ∈ lsome.map f, x ∈ (List.finRange r).map Fin.val := by
          intro x hx
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
          have hsi := (List.mem_filter.mp hi).2
          have hd : cycSub i j < r := (specInCol_iff s j).mp hsin i hsi
          exact List.mem_map.mpr ⟨⟨cycSub i j, hd⟩, List.mem_finRange _, rfl⟩
        have hle := nodup_length_le_of_subset (lsome.map f) ((List.finRange r).map Fin.val) hnd hsub
        simpa [rectSpecCard, lsome] using hle
      have hpow : r ^ (m - rectSpecCard s) = r ^ (r - rectSpecCard s) * r ^ (m - r) := by
        rw [← Nat.pow_add]
        have : r - rectSpecCard s + (m - r) = m - rectSpecCard s := by omega
        rw [this]
      rw [hpow, Nat.mul_assoc]
      exact Nat.le_refl _
  have hsum2 := list_sum_map_le (List.finRange m) _ _ (fun j _ => hcol_le j)
  rw [list_sum_swap (List.finRange m) (rectCircuits M)] at hsum2
  refine Nat.le_trans hsum2 ?_
  have hswap : ((rectCircuits M).map (fun s =>
        ((List.finRange m).map (fun j =>
          if specInCol s j then r ^ (r - rectSpecCard s) * (r ^ (m - r) * (permSlotCount r hr) ^ m) else 0)).sum)).sum =
      ((rectCircuits M).map (fun s =>
        (Ncirc s * r ^ (r - rectSpecCard s)) * (r ^ (m - r) * (permSlotCount r hr) ^ m))).sum := by
    congr 1
    apply List.map_congr_left
    intro s _
    have haux : ∀ (l : List (Fin m)) (c : Nat),
        (l.map (fun j => if specInCol s j then c else 0)).sum = (l.filter (specInCol s)).length * c := by
      intro l c
      induction l with
      | nil => simp
      | cons a t ih =>
        cases ha : specInCol s a
        · simp [ha, ih]
        · simp [ha, ih, Nat.add_mul, Nat.add_comm]
    rw [haux, ← Nat.mul_assoc]
    rfl
  rw [hswap, list_sum_map_mul_right]
  exact Nat.le_refl _

-- ============================================================================
-- SECTION 8: CYCLIC `(r - 1)`-INTERVAL PACKING `F_cyc*` AND THEOREM 2b
-- ============================================================================

def sDiff {N : Nat} (A B : Subset N) : Subset N :=
  fun e => A e && !B e

theorem subCard_union_le_cover_diffs {N : Nat} (A B C : Subset N) :
    subCard (sUnion A B) ≤ subCard C + subCard (sDiff A C) + subCard (sDiff B C) := by
  have hsub : isSub (sUnion A B) (sUnion C (sUnion (sDiff A C) (sDiff B C))) := by
    intro e he
    simp only [sUnion, sDiff] at he ⊢
    cases hce : C e <;> cases hae : A e <;> cases hbe : B e <;> simp_all
  have h1 := subCard_mono hsub
  have h2 := subCard_union_add_inter C (sUnion (sDiff A C) (sDiff B C))
  have h3 := subCard_union_add_inter (sDiff A C) (sDiff B C)
  omega

def cycTupleSub {m r : Nat} (j : Fin m) (t : Fin (r - 1) → Fin r) : Subset (m * r) :=
  fun e =>
    if hr : r > 0 then
      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      if hd : cycSub i j < r - 1 then
        t ⟨cycSub i j, hd⟩ == c
      else false
    else false

theorem cycTupleSub_rectIdx {m r : Nat} (j i : Fin m) (t : Fin (r - 1) → Fin r) (c : Fin r) :
    cycTupleSub j t (rectIdx i c) =
      if hd : cycSub i j < r - 1 then t ⟨cycSub i j, hd⟩ == c else false := by
  have hr : r > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r + c.val) / r = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r + c.val) % r = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [cycTupleSub, rectIdx, hr, dite_true]
  have hi : (⟨(i.val * r + c.val) / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ (rectIdx i c).isLt)⟩ : Fin m) = i :=
    Fin.ext hdiv
  simp only [hi, hmod]

theorem subCard_cycTupleSub {m r : Nat} (hr : r ≥ 2) (hrm : r ≤ m)
    (j : Fin m) (t : Fin (r - 1) → Fin r) :
    subCard (cycTupleSub j t) = r - 1 := by
  have hm : m > 0 := by omega
  let l := (List.finRange (m * r)).filter (cycTupleSub j t)
  let f : Fin (r - 1) → Fin (m * r) := fun u => rectIdx (cycAdd hm j u.val) (t u)
  let img := (List.finRange (r - 1)).map f
  have hnd_l : l.Nodup := (List.nodup_finRange _).filter _
  have hnd_img : img.Nodup := nodup_map_of_inj (List.nodup_finRange _) (fun a _ b _ hab => by
    have hrow := (rectIdx_inj hab).1
    have h1 := cycSub_cycAdd hm j a.val (by omega)
    have h2 := cycSub_cycAdd hm j b.val (by omega)
    rw [hrow] at h1
    exact Fin.ext (h1.symm.trans h2))
  have hsub1 : ∀ x ∈ l, x ∈ img := by
    intro x hx
    have hct := (List.mem_filter.mp hx).2
    let i : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let c : Fin r := ⟨x.val % r, Nat.mod_lt x.val (by omega)⟩
    have hx_eq : x = rectIdx i c := rectIdx_decomp (by omega) x
    rw [hx_eq, cycTupleSub_rectIdx] at hct
    by_cases hd : cycSub i j < r - 1
    · simp only [hd, dite_true] at hct
      have htc : t ⟨cycSub i j, hd⟩ = c := (beq_fin_eq ..).mp hct
      let u : Fin (r - 1) := ⟨cycSub i j, hd⟩
      have hi_eq : cycAdd hm j u.val = i := cycAdd_cycSub hm i j
      refine List.mem_map.mpr ⟨u, List.mem_finRange u, ?_⟩
      dsimp only [f]; rw [hi_eq, htc, ← hx_eq]
    · simp [hd] at hct
  have hsub2 : ∀ x ∈ img, x ∈ l := by
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    dsimp only [f]; rw [cycTupleSub_rectIdx]
    have hcs : cycSub (cycAdd hm j u.val) j = u.val := cycSub_cycAdd hm j u.val (by omega)
    have hd : cycSub (cycAdd hm j u.val) j < r - 1 := by rw [hcs]; exact u.isLt
    simp only [hd, dite_true]
    have hfin : (⟨cycSub (cycAdd hm j u.val) j, hd⟩ : Fin (r - 1)) = u := Fin.ext hcs
    rw [hfin]; simp
  have hle1 := nodup_length_le_of_subset l img hnd_l hsub1
  have hle2 := nodup_length_le_of_subset img l hnd_img hsub2
  have himg : img.length = r - 1 := by simp [img]
  show l.length = r - 1
  omega

def specMissing {m r : Nat} (s : RectSpec m r) (j : Fin m) (t : Fin (r - 1) → Fin r) : Nat :=
  ((List.finRange m).filter (fun i =>
    match s i with
    | none => false
    | some v => if hd : cycSub i j < r - 1 then !(t ⟨cycSub i j, hd⟩ == v) else true)).length

theorem subCard_sDiff_rectSpec_cycTuple {m r : Nat} (hr : r > 0) (s : RectSpec m r)
    (j : Fin m) (t : Fin (r - 1) → Fin r) :
    subCard (sDiff (rectSpecToSub s) (cycTupleSub j t)) = specMissing s j t := by
  let l := (List.finRange (m * r)).filter (sDiff (rectSpecToSub s) (cycTupleSub j t))
  let rmiss := (List.finRange m).filter (fun i =>
    match s i with
    | none => false
    | some v => if hd : cycSub i j < r - 1 then !(t ⟨cycSub i j, hd⟩ == v) else true)
  let img := rmiss.map (fun i => match s i with | none => rectIdx i ⟨0, hr⟩ | some v => rectIdx i v)
  have hnd_l : l.Nodup := (List.nodup_finRange _).filter _
  have hnd_r : rmiss.Nodup := (List.nodup_finRange _).filter _
  have hnd_img : img.Nodup := nodup_map_of_inj hnd_r (fun a ha b hb hab => by
    have ha' := (List.mem_filter.mp ha).2
    have hb' := (List.mem_filter.mp hb).2
    cases hsa : s a with
    | none => simp [hsa] at ha'
    | some va =>
      cases hsb : s b with
      | none => simp [hsb] at hb'
      | some vb => simp only [hsa, hsb] at hab; exact (rectIdx_inj hab).1)
  have hsub1 : ∀ x ∈ l, x ∈ img := by
    intro x hx
    have hsd := (List.mem_filter.mp hx).2
    let i : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let c : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx i c := rectIdx_decomp hr x
    rw [hx_eq] at hsd
    simp only [sDiff, rectSpecToSub_rectIdx, cycTupleSub_rectIdx, Bool.and_eq_true, Bool.not_eq_true'] at hsd
    cases hsi : s i with
    | none => simp [hsi] at hsd
    | some v =>
      simp only [hsi] at hsd
      have hvc : v = c := (beq_fin_eq v c).mp hsd.1
      rw [hx_eq, ← hvc]
      refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, ?_⟩, by simp [hsi]⟩
      simp only [hsi]
      by_cases hd : cycSub i j < r - 1
      · simp only [hd, dite_true] at hsd ⊢
        rw [hvc, hsd.2]; rfl
      · simp [hd]
  have hsub2 : ∀ x ∈ img, x ∈ l := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hmi := (List.mem_filter.mp hi).2
    cases hsi : s i with
    | none => simp [hsi] at hmi
    | some v =>
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      simp only [hsi, sDiff, rectSpecToSub_rectIdx, cycTupleSub_rectIdx, beq_self_eq_true, Bool.true_and]
      simp only [hsi] at hmi
      by_cases hd : cycSub i j < r - 1
      · simp only [hd, dite_true] at hmi ⊢; exact hmi
      · simp [hd]
  have hle1 := nodup_length_le_of_subset l img hnd_l hsub1
  have hle2 := nodup_length_le_of_subset img l hnd_img hsub2
  have himg : img.length = rmiss.length := List.length_map ..
  show l.length = rmiss.length
  omega

def inFcyc {m r : Nat} (s : RectSpec m r) (jt : Fin m × (Fin (r - 1) → Fin r)) : Bool :=
  decide (specMissing s jt.1 jt.2 ≤ 1)

def Ucyc (m r : Nat) : List (Fin m × (Fin (r - 1) → Fin r)) :=
  (List.finRange m).flatMap (fun j => (allFuncs (r - 1) r).map (fun t => (j, t)))

theorem Ucyc_length (m r : Nat) : (Ucyc m r).length = m * r ^ (r - 1) := by
  have h := list_length_flatMap_const (List.finRange m)
    (fun j => (allFuncs (r - 1) r).map (fun t => (j, t))) (r ^ (r - 1))
    (fun j _ => by simp [allFuncs, allMaps_length])
  simpa [Ucyc] using h

theorem Ucyc_nodup (m r : Nat) : (Ucyc m r).Nodup := by
  apply nodup_flatMap_disjoint (List.nodup_finRange m)
  · intro j _
    exact nodup_map_of_inj (allMaps_nodup (List.finRange r) (List.nodup_finRange r) (r - 1))
      (fun a _ b _ h => by cases h; rfl)
  · intro j₁ _ j₂ _ hne jt h1 h2
    obtain ⟨t₁, _, ht₁⟩ := List.mem_map.mp h1
    obtain ⟨t₂, _, ht₂⟩ := List.mem_map.mp h2
    rw [← ht₁] at ht₂
    exact hne (Prod.mk.inj ht₂).1.symm

theorem mem_Ucyc {m r : Nat} (jt : Fin m × (Fin (r - 1) → Fin r)) : jt ∈ Ucyc m r := by
  refine List.mem_flatMap.mpr ⟨jt.1, List.mem_finRange jt.1, ?_⟩
  exact List.mem_map.mpr ⟨jt.2, allMaps_complete (List.finRange r) List.mem_finRange (r - 1) jt.2, rfl⟩

-- Disjointness of `F_cyc*(s₁)` and `F_cyc*(s₂)` for distinct copaving circuits!
theorem inFcyc_disjoint {m r : Nat} (hr : r ≥ 2) (hrm : r + 1 ≤ m)
    (M : Matroid (m * r) r) (hcop : M.isCopaving)
    {s₁ s₂ : RectSpec m r} (hc1 : M.isCircuit (rectSpecToSub s₁)) (hc2 : M.isCircuit (rectSpecToSub s₂))
    (hne : s₁ ≠ s₂) (jt : Fin m × (Fin (r - 1) → Fin r)) :
    ¬ (inFcyc s₁ jt = true ∧ inFcyc s₂ jt = true) := by
  rintro ⟨h1, h2⟩
  have hm1 : specMissing s₁ jt.1 jt.2 ≤ 1 := of_decide_eq_true h1
  have hm2 : specMissing s₂ jt.1 jt.2 ≤ 1 := of_decide_eq_true h2
  have hsub_ne : rectSpecToSub s₁ ≠ rectSpecToSub s₂ := fun h => hne (rectSpecToSub_inj h)
  have hrlt : r < m * r := by
    have : 2 * r ≤ m * r := Nat.mul_le_mul_right r (by omega)
    omega
  have hge := M.copaving_circuit_union_ge hrlt hcop hc1 hc2 hsub_ne
  have hle := subCard_union_le_cover_diffs (rectSpecToSub s₁) (rectSpecToSub s₂) (cycTupleSub jt.1 jt.2)
  rw [subCard_cycTupleSub hr (by omega) jt.1 jt.2,
      subCard_sDiff_rectSpec_cycTuple (by omega) s₁ jt.1 jt.2,
      subCard_sDiff_rectSpec_cycTuple (by omega) s₂ jt.1 jt.2] at hle
  omega

-- Exact counting of `F_cyc*(s)` slice at a fixed `j : Fin m`!
def missRows {m r : Nat} (s : RectSpec m r) (j : Fin m) : Nat :=
  ((List.finRange m).filter (fun i => (s i).isSome && !inInt m (r - 1) j i)).length

def specOnInt {m r : Nat} (hm : m > 0) (s : RectSpec m r) (j : Fin m) (u : Fin (r - 1)) : Option (Fin r) :=
  s (cycAdd hm j u.val)

theorem specOnInt_card {m r : Nat} (hr : r ≥ 2) (hrm : r ≤ m) (s : RectSpec m r) (j : Fin m) :
    ((List.finRange (r - 1)).filter (fun u => (specOnInt (by omega) s j u).isSome)).length +
      missRows s j = rectSpecCard s := by
  have hm : m > 0 := by omega
  let lsome := (List.finRange m).filter (fun i => (s i).isSome)
  have hsplit := list_filter_compl_add lsome (inInt m (r - 1) j)
  have hmiss : (lsome.filter (fun i => !inInt m (r - 1) j i)).length = missRows s j := by
    simp only [lsome, missRows, List.filter_filter]
    congr 1
    apply list_filter_eq_of_pointwise
    intro i _; simp [Bool.and_comm]
  have hin : (lsome.filter (inInt m (r - 1) j)).length =
      ((List.finRange (r - 1)).filter (fun u => (specOnInt hm s j u).isSome)).length := by
    let l1 := lsome.filter (inInt m (r - 1) j)
    let l2 := (List.finRange (r - 1)).filter (fun u => (specOnInt hm s j u).isSome)
    let img := l2.map (fun u => cycAdd hm j u.val)
    have hnd1 : l1.Nodup := ((List.nodup_finRange m).filter _).filter _
    have hnd2 : l2.Nodup := (List.nodup_finRange _).filter _
    have hnd_img : img.Nodup := nodup_map_of_inj hnd2 (fun a _ b _ hab => by
      have h1 := cycSub_cycAdd hm j a.val (by omega)
      have h2 := cycSub_cycAdd hm j b.val (by omega)
      rw [hab] at h1; exact Fin.ext (h1.symm.trans h2))
    have hsub1 : ∀ i ∈ l1, i ∈ img := by
      intro i hi
      have ⟨hsi_m, hini⟩ := List.mem_filter.mp hi
      have hsi := (List.mem_filter.mp hsi_m).2
      have hd : cycSub i j < r - 1 := (inInt_iff j i).mp hini
      let u : Fin (r - 1) := ⟨cycSub i j, hd⟩
      have hi_eq : cycAdd hm j u.val = i := cycAdd_cycSub hm i j
      refine List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, ?_⟩, hi_eq⟩
      simp only [specOnInt, hi_eq]; exact hsi
    have hsub2 : ∀ i ∈ img, i ∈ l1 := by
      intro i hi
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
      have hsu := (List.mem_filter.mp hu).2
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _, hsu⟩, ?_⟩
      rw [inInt_iff, cycSub_cycAdd hm j u.val (by omega)]; exact u.isLt
    have hle1 := nodup_length_le_of_subset l1 img hnd1 hsub1
    have hle2 := nodup_length_le_of_subset img l1 hnd_img hsub2
    have himg : img.length = l2.length := List.length_map ..
    show l1.length = l2.length
    omega
  show ((List.finRange (r - 1)).filter (fun u => (specOnInt hm s j u).isSome)).length + missRows s j = lsome.length
  omega

theorem specMissing_eq_add {m r : Nat} (hr : r ≥ 2) (hrm : r ≤ m) (s : RectSpec m r)
    (j : Fin m) (t : Fin (r - 1) → Fin r) :
    specMissing s j t =
      missRows s j +
      ((List.finRange (r - 1)).filter (fun u =>
        match specOnInt (by omega) s j u with
        | none => false
        | some v => !(t u == v))).length := by
  have hm : m > 0 := by omega
  let p : Fin m → Bool := fun i =>
    match s i with
    | none => false
    | some v => if hd : cycSub i j < r - 1 then !(t ⟨cycSub i j, hd⟩ == v) else true
  have hsplit := list_filter_compl_add ((List.finRange m).filter p) (inInt m (r - 1) j)
  have hpart_out : (((List.finRange m).filter p).filter (fun i => !inInt m (r - 1) j i)).length = missRows s j := by
    simp only [missRows, List.filter_filter]
    congr 1
    apply list_filter_eq_of_pointwise
    intro i _
    cases hsi : s i with
    | none => simp [p, hsi]
    | some v =>
      by_cases hd : cycSub i j < r - 1
      · simp [p, hsi, inInt, hd]
      · simp [p, hsi, inInt, hd]
  have hpart_in : (((List.finRange m).filter p).filter (inInt m (r - 1) j)).length =
      ((List.finRange (r - 1)).filter (fun u =>
        match specOnInt hm s j u with | none => false | some v => !(t u == v))).length := by
    let l1 := ((List.finRange m).filter p).filter (inInt m (r - 1) j)
    let l2 := (List.finRange (r - 1)).filter (fun u =>
      match specOnInt hm s j u with | none => false | some v => !(t u == v))
    let img := l2.map (fun u => cycAdd hm j u.val)
    have hnd1 : l1.Nodup := ((List.nodup_finRange m).filter _).filter _
    have hnd2 : l2.Nodup := (List.nodup_finRange _).filter _
    have hnd_img : img.Nodup := nodup_map_of_inj hnd2 (fun a _ b _ hab => by
      have h1 := cycSub_cycAdd hm j a.val (by omega)
      have h2 := cycSub_cycAdd hm j b.val (by omega)
      rw [hab] at h1; exact Fin.ext (h1.symm.trans h2))
    have hsub1 : ∀ i ∈ l1, i ∈ img := by
      intro i hi
      have ⟨hpi_m, hini⟩ := List.mem_filter.mp hi
      have hpi := (List.mem_filter.mp hpi_m).2
      have hd : cycSub i j < r - 1 := (inInt_iff j i).mp hini
      let u : Fin (r - 1) := ⟨cycSub i j, hd⟩
      have hi_eq : cycAdd hm j u.val = i := cycAdd_cycSub hm i j
      refine List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, ?_⟩, hi_eq⟩
      simp only [specOnInt, hi_eq]
      dsimp only [p] at hpi
      cases hsi : s i with
      | none => simp [hsi] at hpi
      | some v => simp only [hsi, hd, dite_true] at hpi ⊢; exact hpi
    have hsub2 : ∀ i ∈ img, i ∈ l1 := by
      intro i hi
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
      have htu := (List.mem_filter.mp hu).2
      have hcs : cycSub (cycAdd hm j u.val) j = u.val := cycSub_cycAdd hm j u.val (by omega)
      have hd : cycSub (cycAdd hm j u.val) j < r - 1 := by rw [hcs]; exact u.isLt
      have hfin : (⟨cycSub (cycAdd hm j u.val) j, hd⟩ : Fin (r - 1)) = u := Fin.ext hcs
      refine List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, (inInt_iff j _).mpr hd⟩
      dsimp only [p]
      dsimp only [specOnInt] at htu
      cases hsi : s (cycAdd hm j u.val) with
      | none => simp [hsi] at htu
      | some v => simp only [hd, dite_true, hfin]; simp only [hsi] at htu; exact htu
    have hle1 := nodup_length_le_of_subset l1 img hnd1 hsub1
    have hle2 := nodup_length_le_of_subset img l1 hnd_img hsub2
    have himg : img.length = l2.length := List.length_map ..
    show l1.length = l2.length
    omega
  show ((List.finRange m).filter p).length = _
  omega

-- Helper: count tuples in `allFuncs q r` matching `w : Fin q → Option (Fin r)`!
theorem count_allFuncs_match_opt {q r : Nat} (w : Fin q → Option (Fin r)) :
    ((allFuncs q r).filter (fun t =>
      (List.finRange q).all (fun u => match w u with | none => true | some v => t u == v))).length =
    r ^ (q - ((List.finRange q).filter (fun u => (w u).isSome)).length) := by
  let cond : Fin q → Fin r → Bool := fun u x => match w u with | none => true | some v => x == v
  have h := count_allMaps_filter (List.finRange r) q cond
  change ((allMaps (List.finRange r) q).filter (fun t => (List.finRange q).all (fun u => cond u (t u)))).length = _
  rw [h]
  have hmap : (List.finRange q).map (fun u => ((List.finRange r).filter (cond u)).length) =
      (List.finRange q).map (fun u => if (w u).isSome then 1 else r) := by
    apply List.map_congr_left
    intro u _
    cases hwu : w u with
    | none =>
      have hf : (List.finRange r).filter (cond u) = List.finRange r := by
        rw [list_filter_eq_of_pointwise _ _ (fun _ => true) (fun _ _ => by simp [cond, hwu])]; simp
      simp [hf]
    | some v =>
      have hf : ((List.finRange r).filter (cond u)).length = 1 := by
        have h1 : (List.finRange r).filter (cond u) = (List.finRange r).filter (sInsert (sEmpty r) v) :=
          list_filter_eq_of_pointwise _ _ _ (fun x _ => by
            simp only [cond, hwu, sInsert, sEmpty]
            cases (x == v) <;> simp)
        rw [h1, list_filter_single_nodup (List.finRange r) (List.nodup_finRange _) v (List.mem_finRange v) _ rfl]
        have h0 : ((List.finRange r).filter (sEmpty r)).length = 0 :=
          (subCard_eq_zero_iff (sEmpty r)).mpr (fun _ => rfl)
        omega
      simp [hf]
  rw [hmap, foldl_mul_if, Nat.one_pow, Nat.one_mul]
  have hcompl := list_filter_compl_add (List.finRange q) (fun u => (w u).isSome)
  rw [List.length_finRange] at hcompl
  have heq : ((List.finRange q).filter (fun u => !(w u).isSome)).length =
      q - ((List.finRange q).filter (fun u => (w u).isSome)).length := by omega
  rw [heq]

-- Helper: count tuples in `allFuncs q r` disagreeing with `w` ONLY at `u0` (where `w u0 = some v0`)!
theorem count_allFuncs_one_mismatch {q r : Nat} (w : Fin q → Option (Fin r))
    (u0 : Fin q) (v0 : Fin r) (hw0 : w u0 = some v0) :
    ((allFuncs q r).filter (fun t =>
      (List.finRange q).all (fun u =>
        if u == u0 then !(t u == v0)
        else match w u with | none => true | some v => t u == v))).length =
    (r - 1) * r ^ (q - ((List.finRange q).filter (fun u => (w u).isSome)).length) := by
  let cond : Fin q → Fin r → Bool := fun u x =>
    if u == u0 then !(x == v0) else match w u with | none => true | some v => x == v
  have h := count_allMaps_filter (List.finRange r) q cond
  change ((allMaps (List.finRange r) q).filter (fun t => (List.finRange q).all (fun u => cond u (t u)))).length = _
  rw [h]
  let l0 := (List.finRange q).map (fun u => ((List.finRange r).filter (cond u)).length)
  have hval : ∀ u : Fin q,
      ((List.finRange r).filter (cond u)).length =
      if u == u0 then (r - 1) else if (w u).isSome then 1 else r := by
    intro u
    by_cases hu : u = u0
    · subst hu
      have h1 : (List.finRange r).filter (cond u) = (List.finRange r).filter (fun x => !(x == v0)) :=
        list_filter_eq_of_pointwise _ _ _ (fun _ _ => by simp [cond])
      have hcompl := list_filter_compl_add (List.finRange r) (fun x => x == v0)
      have hsingle : ((List.finRange r).filter (fun x => x == v0)).length = 1 := by
        have h2 : (List.finRange r).filter (fun x => x == v0) = (List.finRange r).filter (sInsert (sEmpty r) v0) :=
          list_filter_eq_of_pointwise _ _ _ (fun x _ => by simp only [sInsert, sEmpty]; cases (x == v0) <;> simp)
        rw [h2, list_filter_single_nodup (List.finRange r) (List.nodup_finRange _) v0 (List.mem_finRange v0) _ rfl]
        have h0 : ((List.finRange r).filter (sEmpty r)).length = 0 :=
          (subCard_eq_zero_iff (sEmpty r)).mpr (fun _ => rfl)
        omega
      rw [List.length_finRange] at hcompl
      simp only [beq_self_eq_true, ite_true, h1]; omega
    · simp only [beq_fin_false_of_ne hu, Bool.false_eq_true, ite_false]
      cases hwu : w u with
      | none =>
        have hf : (List.finRange r).filter (cond u) = List.finRange r := by
          rw [list_filter_eq_of_pointwise _ _ (fun _ => true) (fun _ _ => by
            simp only [cond, beq_fin_false_of_ne hu, Bool.false_eq_true, ite_false, hwu])]; simp
        simp [hf]
      | some v =>
        have hf : ((List.finRange r).filter (cond u)).length = 1 := by
          have h1 : (List.finRange r).filter (cond u) = (List.finRange r).filter (sInsert (sEmpty r) v) :=
            list_filter_eq_of_pointwise _ _ _ (fun x _ => by
              simp only [cond, beq_fin_false_of_ne hu, Bool.false_eq_true, ite_false, hwu, sInsert, sEmpty]
              cases (x == v) <;> simp)
          rw [h1, list_filter_single_nodup (List.finRange r) (List.nodup_finRange _) v (List.mem_finRange v) _ rfl]
          have h0 : ((List.finRange r).filter (sEmpty r)).length = 0 :=
            (subCard_eq_zero_iff (sEmpty r)).mpr (fun _ => rfl)
          omega
        simp [hf]
  have hprod : ∀ (l : List (Fin q)) (acc : Nat), l.Nodup →
      (l.map (fun u => if u == u0 then (r - 1) else if (w u).isSome then 1 else r)).foldl (· * ·) acc =
      acc * (if u0 ∈ l then r - 1 else 1) * r ^ (l.filter (fun u => !(w u).isSome)).length := by
    intro l
    induction l with
    | nil => intro acc _; simp
    | cons a t ih =>
      intro acc hnd
      have ⟨hnat, hndt⟩ := List.nodup_cons.mp hnd
      simp only [List.map_cons, List.foldl_cons, List.filter_cons]
      rw [ih _ hndt]
      by_cases ha0 : a = u0
      · subst ha0
        have hw_some : (w a).isSome = true := by simp [hw0]
        simp only [beq_self_eq_true, ite_true, List.mem_cons_self, hnat, ite_false, hw_some, Bool.not_true, Bool.false_eq_true]
        rw [Nat.mul_one]
      · have hmem : (u0 ∈ a :: t) ↔ (u0 ∈ t) := by
          simp [List.mem_cons, Ne.symm ha0]
        simp only [beq_fin_false_of_ne ha0, Bool.false_eq_true, ite_false, hmem]
        cases hwa : (w a).isSome
        · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, List.length_cons, Nat.pow_succ]
          by_cases hu0t : u0 ∈ t
          · simp only [hu0t, ite_true]
            rw [Nat.mul_right_comm acc r (r - 1), Nat.mul_assoc, Nat.mul_comm r, ← Nat.mul_assoc]
          · simp only [hu0t, ite_false, Nat.mul_one]
            rw [Nat.mul_assoc, Nat.mul_comm r, ← Nat.mul_assoc]
        · simp [Nat.mul_one]
  rw [List.map_congr_left (fun u _ => hval u)]
  have hp := hprod (List.finRange q) 1 (List.nodup_finRange q)
  simp only [List.mem_finRange, ite_true, Nat.one_mul] at hp
  rw [hp]
  have hcompl := list_filter_compl_add (List.finRange q) (fun u => (w u).isSome)
  rw [List.length_finRange] at hcompl
  have heq : ((List.finRange q).filter (fun u => !(w u).isSome)).length =
      q - ((List.finRange q).filter (fun u => (w u).isSome)).length := by omega
  rw [heq]

-- Exact slice count of `inFcyc s (j, ·)` when `missRows s j = 1`!
theorem count_Fcyc_slice_miss1 {m r : Nat} (hr : r ≥ 2) (hrm : r ≤ m) (s : RectSpec m r)
    (j : Fin m) (hm1 : missRows s j = 1) (_hkpos : 1 ≤ rectSpecCard s) :
    ((allFuncs (r - 1) r).filter (fun t => inFcyc s (j, t))).length =
      r ^ (r - rectSpecCard s) := by
  have hm : m > 0 := by omega
  have hcard := specOnInt_card hr hrm s j
  have hfilt : (allFuncs (r - 1) r).filter (fun t => inFcyc s (j, t)) =
      (allFuncs (r - 1) r).filter (fun t =>
        (List.finRange (r - 1)).all (fun u => match specOnInt hm s j u with | none => true | some v => t u == v)) := by
    apply list_filter_eq_of_pointwise
    intro t _
    have hmis := specMissing_eq_add hr hrm s j t
    rw [hm1] at hmis
    simp only [inFcyc]
    have h0_iff : ((List.finRange (r - 1)).filter (fun u =>
        match specOnInt hm s j u with | none => false | some v => !(t u == v))).length = 0 ↔
        (List.finRange (r - 1)).all (fun u =>
          match specOnInt hm s j u with | none => true | some v => t u == v) = true := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.all_eq_true]
      constructor
      · intro h u hu
        have h' := h u hu
        cases hsu : specOnInt hm s j u with
        | none => rfl
        | some v =>
          simp only [hsu] at h'
          cases htv : (t u == v)
          · exfalso; exact h' (by simp [htv])
          · exact htv
      · intro h u hu
        have h' := h u hu
        cases hsu : specOnInt hm s j u with
        | none => simp
        | some v => simp only [hsu] at h'; simp [h']
    by_cases hle : specMissing s j t ≤ 1
    · have hzero : ((List.finRange (r - 1)).filter (fun u =>
          match specOnInt hm s j u with | none => false | some v => !(t u == v))).length = 0 := by omega
      simp [hle, h0_iff.mp hzero]
    · have hne0 : ¬ ((List.finRange (r - 1)).filter (fun u =>
          match specOnInt hm s j u with | none => false | some v => !(t u == v))).length = 0 := by omega
      have hfa : (List.finRange (r - 1)).all (fun u =>
          match specOnInt hm s j u with | none => true | some v => t u == v) = false := by
        cases hall : (List.finRange (r - 1)).all _
        · rfl
        · exact absurd (h0_iff.mpr hall) hne0
      simp [hle, hfa]
  rw [hfilt, count_allFuncs_match_opt (specOnInt hm s j)]
  have hexp : r - 1 - ((List.finRange (r - 1)).filter (fun u => (specOnInt hm s j u).isSome)).length =
      r - rectSpecCard s := by omega
  rw [hexp]

-- Exact slice count of `inFcyc s (j, ·)` when `missRows s j = 0`!
theorem count_Fcyc_slice_miss0 {m r : Nat} (hr : r ≥ 2) (hrm : r ≤ m) (s : RectSpec m r)
    (j : Fin m) (hm0 : missRows s j = 0) :
    ((allFuncs (r - 1) r).filter (fun t => inFcyc s (j, t))).length =
      (1 + rectSpecCard s * (r - 1)) * r ^ (r - 1 - rectSpecCard s) := by
  have hm : m > 0 := by omega
  let w := specOnInt hm s j
  have hcard : ((List.finRange (r - 1)).filter (fun u => (w u).isSome)).length = rectSpecCard s := by
    have := specOnInt_card hr hrm s j; dsimp only [w]; omega
  let U := allFuncs (r - 1) r
  let l_exact := U.filter (fun t =>
    (List.finRange (r - 1)).all (fun u => match w u with | none => true | some v => t u == v))
  let oneMis : Fin (r - 1) → List (Fin (r - 1) → Fin r) := fun u0 =>
    match w u0 with
    | none => []
    | some v0 => U.filter (fun t =>
        (List.finRange (r - 1)).all (fun u =>
          if u == u0 then !(t u == v0)
          else match w u with | none => true | some v => t u == v))
  let usome := (List.finRange (r - 1)).filter (fun u => (w u).isSome)
  let l_one := usome.flatMap oneMis
  let l_tot := l_exact ++ l_one
  let l_fcyc := U.filter (fun t => inFcyc s (j, t))
  have hndU : U.Nodup := allMaps_nodup (List.finRange r) (List.nodup_finRange r) (r - 1)
  have hnd_ex : l_exact.Nodup := hndU.filter _
  have hnd_one : l_one.Nodup := by
    apply nodup_flatMap_disjoint ((List.nodup_finRange _).filter _)
    · intro u0 hu0
      cases hwu : w u0 with
      | none => simp only [oneMis, hwu]; exact List.nodup_nil
      | some v0 => simp only [oneMis, hwu]; exact hndU.filter _
    · intro u1 hu1 u2 hu2 hne t ht1 ht2
      have h1s := (List.mem_filter.mp hu1).2
      cases hw1 : w u1 with
      | none => simp [hw1] at h1s
      | some v1 =>
        have h2s := (List.mem_filter.mp hu2).2
        cases hw2 : w u2 with
        | none => simp [hw2] at h2s
        | some v2 =>
          simp only [oneMis, hw1] at ht1
          simp only [oneMis, hw2] at ht2
          have h1all := List.all_eq_true.mp (List.mem_filter.mp ht1).2 u1 (List.mem_finRange u1)
          have h2all := List.all_eq_true.mp (List.mem_filter.mp ht2).2 u1 (List.mem_finRange u1)
          simp only [beq_self_eq_true, ite_true] at h1all
          simp only [beq_fin_false_of_ne hne, Bool.false_eq_true, ite_false, hw1] at h2all
          rw [h2all] at h1all; cases h1all
  have hdisj_ex_one : ∀ t ∈ l_exact, t ∉ l_one := by
    intro t htex htone
    obtain ⟨u0, hu0, htu0⟩ := List.mem_flatMap.mp htone
    have h0s := (List.mem_filter.mp hu0).2
    cases hw0 : w u0 with
    | none => simp [hw0] at h0s
    | some v0 =>
      simp only [oneMis, hw0] at htu0
      have h1 := List.all_eq_true.mp (List.mem_filter.mp htex).2 u0 (List.mem_finRange u0)
      have h2 := List.all_eq_true.mp (List.mem_filter.mp htu0).2 u0 (List.mem_finRange u0)
      simp only [hw0] at h1
      simp only [beq_self_eq_true, ite_true] at h2
      rw [h1] at h2; cases h2
  have hnd_tot : l_tot.Nodup := List.nodup_append.mpr ⟨hnd_ex, hnd_one, fun a ha b hb hab => hdisj_ex_one a ha (hab ▸ hb)⟩
  have hnd_fcyc : l_fcyc.Nodup := hndU.filter _
  have hsub1 : ∀ t ∈ l_fcyc, t ∈ l_tot := by
    intro t ht
    have ⟨htU, hinf⟩ := List.mem_filter.mp ht
    have hmis : specMissing s j t ≤ 1 := of_decide_eq_true hinf
    rw [specMissing_eq_add hr hrm s j t, hm0, Nat.zero_add] at hmis
    let misList := (List.finRange (r - 1)).filter (fun u =>
      match w u with | none => false | some v => !(t u == v))
    cases hml : misList with
    | nil =>
      refine List.mem_append_left _ (List.mem_filter.mpr ⟨htU, List.all_eq_true.mpr (fun u hu => ?_)⟩)
      have hnu : u ∉ misList := by rw [hml]; exact fun h => nomatch h
      cases hwu : w u with
      | none => rfl
      | some v =>
        cases htv : (t u == v)
        · exfalso; exact hnu (List.mem_filter.mpr ⟨hu, by simp [hwu, htv]⟩)
        · exact htv
    | cons u0 rest =>
      have hrest_nil : rest = [] := by
        have : misList.length ≤ 1 := hmis
        rw [hml, List.length_cons] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest_nil
      have hu0_mem : u0 ∈ misList := by rw [hml]; exact List.mem_cons_self ..
      have hu0_p := (List.mem_filter.mp hu0_mem).2
      cases hw0 : w u0 with
      | none => simp [hw0] at hu0_p
      | some v0 =>
        simp only [hw0] at hu0_p
        refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨u0, List.mem_filter.mpr ⟨List.mem_finRange u0, by simp [hw0]⟩, ?_⟩)
        simp only [oneMis, hw0]
        refine List.mem_filter.mpr ⟨htU, List.all_eq_true.mpr (fun u hu => ?_)⟩
        by_cases huu0 : u = u0
        · subst huu0; simp [hu0_p]
        · simp only [beq_fin_false_of_ne huu0, Bool.false_eq_true, ite_false]
          have hnu : u ∉ misList := by rw [hml]; simp [huu0]
          cases hwu : w u with
          | none => rfl
          | some v =>
            cases htv : (t u == v)
            · exfalso; exact hnu (List.mem_filter.mpr ⟨hu, by simp [hwu, htv]⟩)
            · exact htv
  have hsub2 : ∀ t ∈ l_tot, t ∈ l_fcyc := by
    intro t ht
    cases List.mem_append.mp ht with
    | inl htex =>
      have ⟨htU, hall⟩ := List.mem_filter.mp htex
      refine List.mem_filter.mpr ⟨htU, decide_eq_true ?_⟩
      rw [specMissing_eq_add hr hrm s j t, hm0, Nat.zero_add]
      have hnil : (List.finRange (r - 1)).filter (fun u =>
          match w u with | none => false | some v => !(t u == v)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have h1 := List.all_eq_true.mp hall u hu
        cases hwu : w u with
        | none => simp
        | some v => simp [hwu] at h1 ⊢; exact h1
      rw [hnil]; simp
    | inr htone =>
      obtain ⟨u0, hu0, htu0⟩ := List.mem_flatMap.mp htone
      have h0s := (List.mem_filter.mp hu0).2
      cases hw0 : w u0 with
      | none => simp [hw0] at h0s
      | some v0 =>
        simp only [oneMis, hw0] at htu0
        have ⟨htU, hall⟩ := List.mem_filter.mp htu0
        refine List.mem_filter.mpr ⟨htU, decide_eq_true ?_⟩
        rw [specMissing_eq_add hr hrm s j t, hm0, Nat.zero_add]
        let ml := (List.finRange (r - 1)).filter (fun u =>
          match w u with | none => false | some v => !(t u == v))
        have hml_sub : ∀ u ∈ ml, u ∈ [u0] := by
          intro u hu
          have hup := (List.mem_filter.mp hu).2
          have h1 := List.all_eq_true.mp hall u (List.mem_finRange u)
          by_cases huu0 : u = u0
          · subst huu0; exact List.mem_cons_self ..
          · simp only [beq_fin_false_of_ne huu0, Bool.false_eq_true, ite_false] at h1
            cases hwu : w u with
            | none => simp [hwu] at hup
            | some v => simp only [hwu] at h1 hup; rw [h1] at hup; cases hup
        exact nodup_length_le_of_subset ml [u0] ((List.nodup_finRange _).filter _) hml_sub
  classical
  have hle1 := nodup_length_le_of_subset l_fcyc l_tot hnd_fcyc hsub1
  have hle2 := nodup_length_le_of_subset l_tot l_fcyc hnd_tot hsub2
  have hlen_ex : l_exact.length = r ^ (r - 1 - rectSpecCard s) := by
    rw [count_allFuncs_match_opt w, hcard]
  have hlen_one : l_one.length = rectSpecCard s * ((r - 1) * r ^ (r - 1 - rectSpecCard s)) := by
    have hfl := list_length_flatMap_const usome oneMis ((r - 1) * r ^ (r - 1 - rectSpecCard s)) (fun u0 hu0 => by
      have h0s := (List.mem_filter.mp hu0).2
      cases hw0 : w u0 with
      | none => simp [hw0] at h0s
      | some v0 =>
        simp only [oneMis, hw0]
        rw [count_allFuncs_one_mismatch w u0 v0 hw0, hcard])
    rw [hfl, hcard]
  have hlen_tot : l_tot.length = (1 + rectSpecCard s * (r - 1)) * r ^ (r - 1 - rectSpecCard s) := by
    rw [List.length_append, hlen_ex, hlen_one, Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc]
  show l_fcyc.length = _
  omega

-- Run-boundary properties of `missRows s j` and `specInCol s j` on `Fin m` (`m ≥ r + 1`, `r ≥ 3`)!
theorem missRows_eq_zero_iff {m r : Nat} (hr : r ≥ 2) (hrm : r + 1 ≤ m)
    (s : RectSpec m r) (j : Fin m) :
    missRows s j = 0 ↔ specInCol s j = true ∧ specInCol s (cycAdd (by omega) j (m - 1)) = true := by
  have hm : m > 0 := by omega
  let jp := cycAdd hm j (m - 1)
  have h0 : missRows s j = 0 ↔ ∀ i : Fin m, (s i).isSome = true → cycSub i j < r - 1 := by
    simp only [missRows, List.length_eq_zero_iff, List.filter_eq_nil_iff, List.mem_finRange, true_implies]
    constructor
    · intro h i hi
      have h' := h i
      cases hin : inInt m (r - 1) j i
      · exfalso; exact h' (by simp [hi, hin])
      · exact (inInt_iff j i).mp hin
    · intro h i
      cases hsi : (s i).isSome
      · simp
      · simp [(inInt_iff j i).mpr (h i hsi)]
  rw [h0, specInCol_iff, specInCol_iff]
  have hstep : ∀ i : Fin m, cycSub i jp = (cycSub i j + 1) % m := fun i => by
    have h := cycSub_cycAdd_step hm i j (m - 1) (by omega)
    have h1 : m - (m - 1) = 1 := by omega
    rw [h1] at h; exact h
  constructor
  · intro h
    refine ⟨fun i hi => by have := h i hi; omega, fun i hi => ?_⟩
    have hd := h i hi
    rw [hstep i, Nat.mod_eq_of_lt (by omega)]; omega
  · rintro ⟨h1, h2⟩ i hi
    have hd1 := h1 i hi
    have hd2 := h2 i hi
    rw [hstep i] at hd2
    have hlt : cycSub i j + 1 < m := by omega
    rw [Nat.mod_eq_of_lt hlt] at hd2
    omega

theorem missRows_eq_one_of_left {m r : Nat} (hr : r ≥ 2) (hrm : r + 1 ≤ m)
    (s : RectSpec m r) (j : Fin m)
    (hin : specInCol s j = true) (hprev : specInCol s (cycAdd (by omega) j (m - 1)) = false) :
    missRows s j = 1 := by
  have hm : m > 0 := by omega
  have hne0 : missRows s j ≠ 0 := by
    intro h0
    have h2 := ((missRows_eq_zero_iff hr hrm s j).mp h0).2
    rw [h2] at hprev; cases hprev
  let lmiss := (List.finRange m).filter (fun i => (s i).isSome && !inInt m (r - 1) j i)
  let e : Fin m := cycAdd hm j (r - 1)
  have hsub : ∀ i ∈ lmiss, i ∈ [e] := by
    intro i hi
    have hp := (List.mem_filter.mp hi).2
    have ⟨hsi, hnot⟩ := Bool.and_eq_true _ _ |>.mp hp
    have hd_lt : cycSub i j < r := (specInCol_iff s j).mp hin i hsi
    have hd_ge : ¬ (cycSub i j < r - 1) := fun h => by
      have : inInt m (r - 1) j i = true := (inInt_iff j i).mpr h
      rw [this] at hnot; cases hnot
    have heq_d : cycSub i j = r - 1 := by omega
    have hi_eq : i = e := ((cycAdd_eq_iff hm j i (r - 1) (by omega)).mpr heq_d).symm
    subst hi_eq; exact List.mem_cons_self ..
  have hle : missRows s j ≤ 1 := nodup_length_le_of_subset lmiss [e] ((List.nodup_finRange m).filter _) hsub
  omega

theorem missRows_eq_one_of_right {m r : Nat} (hr : r ≥ 2) (hrm : r + 1 ≤ m)
    (s : RectSpec m r) (j : Fin m)
    (hin : specInCol s j = true) (hnext : specInCol s (cycAdd (by omega) j 1) = false) :
    missRows s (cycAdd (by omega) j 1) = 1 := by
  have hm : m > 0 := by omega
  let jn := cycAdd hm j 1
  have hne0 : missRows s jn ≠ 0 := by
    intro h0
    have h1 := ((missRows_eq_zero_iff hr hrm s jn).mp h0).1
    rw [h1] at hnext; cases hnext
  let lmiss := (List.finRange m).filter (fun i => (s i).isSome && !inInt m (r - 1) jn i)
  have hsub : ∀ i ∈ lmiss, i ∈ [j] := by
    intro i hi
    have hp := (List.mem_filter.mp hi).2
    have ⟨hsi, hnot⟩ := Bool.and_eq_true _ _ |>.mp hp
    have hd_lt : cycSub i j < r := (specInCol_iff s j).mp hin i hsi
    have hd_ge : ¬ (cycSub i jn < r - 1) := fun h => by
      have : inInt m (r - 1) jn i = true := (inInt_iff jn i).mpr h
      rw [this] at hnot; cases hnot
    have hstep := cycSub_cycAdd_step hm i j 1 (by omega)
    have hd0 : cycSub i j = 0 := by
      by_cases hz : cycSub i j = 0
      · exact hz
      · exfalso
        have h1 : cycSub i j + (m - 1) = (cycSub i j - 1) + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hstep
        rw [hstep] at hd_ge; omega
    have hi_eq : i = j := by
      have := (cycAdd_eq_iff hm j i 0 hm).mpr hd0
      rw [cycAdd_zero] at this; exact this.symm
    subst hi_eq; exact List.mem_cons_self ..
  have hle : missRows s jn ≤ 1 := nodup_length_le_of_subset lmiss [j] ((List.nodup_finRange m).filter _) hsub
  show missRows s jn = 1
  omega

-- Explicit witness proof that `Ncirc s ≤ r - 1` whenever `rectSpecCard s ≥ 2` and `m ≥ r + 1`!
theorem Ncirc_le_r_sub_one {m r : Nat} (hr : r ≥ 2) (hrm : r + 1 ≤ m)
    (s : RectSpec m r) (hk2 : 2 ≤ rectSpecCard s) :
    Ncirc s ≤ r - 1 := by
  have hm : m > 0 := by omega
  let lsome := (List.finRange m).filter (fun i => (s i).isSome)
  have hls_len : 2 ≤ lsome.length := hk2
  cases hls : lsome with
  | nil => rw [hls] at hls_len; simp at hls_len
  | cons i1 rest =>
    cases hrest : rest with
    | nil => rw [hls, hrest] at hls_len; simp at hls_len
    | cons i2 tail =>
      have hnd : (i1 :: i2 :: tail).Nodup := by rw [← hrest, ← hls]; exact (List.nodup_finRange m).filter _
      have hi12 : i1 ≠ i2 := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      have hi1_mem : i1 ∈ lsome := by rw [hls]; exact List.mem_cons_self ..
      have hi2_mem : i2 ∈ lsome := by rw [hls, hrest]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hi1_some : (s i1).isSome = true := (List.mem_filter.mp hi1_mem).2
      have hi2_some : (s i2).isSome = true := (List.mem_filter.mp hi2_mem).2
      -- Count `{j : cycSub i1 j < r}` = r, and exhibit a `j*` with `cycSub i1 j* < r` and `cycSub i2 j* ≥ r`!
      let A1 := (List.finRange m).filter (fun j => decide (cycSub i1 j < r))
      have hA1_len : A1.length = r := by
        let f : Fin r → Fin m := fun u => cycAdd hm i1 (m - u.val)
        let img := (List.finRange r).map f
        have hndA1 : A1.Nodup := (List.nodup_finRange m).filter _
        have hnd_img : img.Nodup := nodup_map_of_inj (List.nodup_finRange r) (fun a _ b _ hab => by
          have ha : cycSub i1 (f a) = a.val := by
            have := cycSub_cycAdd_step hm i1 i1 (m - a.val) (by omega)
            have h0 : cycSub i1 i1 = 0 := by simp [cycSub]
            rw [h0, Nat.zero_add] at this
            have hsub : m - (m - a.val) = a.val := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)] at this; exact this
          have hb : cycSub i1 (f b) = b.val := by
            have := cycSub_cycAdd_step hm i1 i1 (m - b.val) (by omega)
            have h0 : cycSub i1 i1 = 0 := by simp [cycSub]
            rw [h0, Nat.zero_add] at this
            have hsub : m - (m - b.val) = b.val := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)] at this; exact this
          rw [hab] at ha; exact Fin.ext (ha.symm.trans hb))
        have hsub1 : ∀ j ∈ A1, j ∈ img := by
          intro j hj
          have hd : cycSub i1 j < r := of_decide_eq_true (List.mem_filter.mp hj).2
          let u : Fin r := ⟨cycSub i1 j, hd⟩
          refine List.mem_map.mpr ⟨u, List.mem_finRange u, ?_⟩
          apply cycSub_inj_right hm (i := i1)
          have hu := cycSub_cycAdd_step hm i1 i1 (m - u.val) (by omega)
          have h0 : cycSub i1 i1 = 0 := by simp [cycSub]
          rw [h0, Nat.zero_add] at hu
          have hsub : m - (m - u.val) = u.val := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at hu; exact hu
        have hsub2 : ∀ j ∈ img, j ∈ A1 := by
          intro j hj
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp hj
          refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
          have hu := cycSub_cycAdd_step hm i1 i1 (m - u.val) (by omega)
          have h0 : cycSub i1 i1 = 0 := by simp [cycSub]
          rw [h0, Nat.zero_add] at hu
          have hsub : m - (m - u.val) = u.val := by omega
          rw [hsub, Nat.mod_eq_of_lt (by omega)] at hu; rw [hu]; exact u.isLt
        have hle1 := nodup_length_le_of_subset A1 img hndA1 hsub1
        have hle2 := nodup_length_le_of_subset img A1 hnd_img hsub2
        have himg : img.length = r := by simp [img]
        omega
      let d := cycSub i2 i1
      have hd_pos : 0 < d := by
        by_cases hz : d = 0
        · exfalso
          have h1 := (cycAdd_eq_iff hm i1 i2 0 hm).mpr hz
          rw [cycAdd_zero] at h1; exact hi12 h1
        · omega
      have hd_lt : d < m := cycSub_lt hm i2 i1
      have hex_jstar : ∃ jstar ∈ A1, specInCol s jstar = false := by
        by_cases hmd : m - d ≤ r
        · let js := cycAdd hm i2 1
          have h1 : cycSub i1 js = m - d - 1 := by
            have h12 : cycSub i1 i2 = m - d := by
              have hc := cycSub_cycAdd_step hm i1 i1 d (by omega)
              have hi2_eq : cycAdd hm i1 d = i2 := cycAdd_cycSub hm i2 i1
              have h0 : cycSub i1 i1 = 0 := by simp [cycSub]
              rw [hi2_eq, h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hc; exact hc
            have hst := cycSub_cycAdd_step hm i1 i2 1 (by omega)
            rw [h12] at hst
            have heq : m - d + (m - 1) = (m - d - 1) + m := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hst; exact hst
          have h2 : cycSub i2 js = m - 1 := by
            have hst := cycSub_cycAdd_step hm i2 i2 1 (by omega)
            have h0 : cycSub i2 i2 = 0 := by simp [cycSub]
            rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at hst; exact hst
          refine ⟨js, List.mem_filter.mpr ⟨List.mem_finRange js, decide_eq_true (by omega)⟩, ?_⟩
          cases hsp : specInCol s js
          · rfl
          · exfalso; have := (specInCol_iff s js).mp hsp i2 hi2_some; omega
        · let js := cycAdd hm i1 (m - (r - 1))
          have h1 : cycSub i1 js = r - 1 := by
            have hst := cycSub_cycAdd_step hm i1 i1 (m - (r - 1)) (by omega)
            have h0 : cycSub i1 i1 = 0 := by simp [cycSub]
            rw [h0, Nat.zero_add] at hst
            have hsub : m - (m - (r - 1)) = r - 1 := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)] at hst; exact hst
          have h2 : cycSub i2 js = d + r - 1 := by
            have hst := cycSub_cycAdd_step hm i2 i1 (m - (r - 1)) (by omega)
            have hsub : m - (m - (r - 1)) = r - 1 := by omega
            rw [hsub] at hst
            have heq : cycSub i2 i1 + (r - 1) = d + r - 1 := by omega
            rw [heq, Nat.mod_eq_of_lt (by omega)] at hst; exact hst
          refine ⟨js, List.mem_filter.mpr ⟨List.mem_finRange js, decide_eq_true (by omega)⟩, ?_⟩
          cases hsp : specInCol s js
          · rfl
          · exfalso; have := (specInCol_iff s js).mp hsp i2 hi2_some; omega
      obtain ⟨jstar, hjstar_in, hjstar_false⟩ := hex_jstar
      have hA_sub : ∀ j ∈ (List.finRange m).filter (specInCol s), j ∈ A1 := by
        intro j hj
        have hsp := (List.mem_filter.mp hj).2
        exact List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true ((specInCol_iff s j).mp hsp i1 hi1_some)⟩
      have hjstar_not : jstar ∉ (List.finRange m).filter (specInCol s) := by
        intro h; have := (List.mem_filter.mp h).2; rw [hjstar_false] at this; cases this
      have hle := nodup_length_le_of_subset (jstar :: (List.finRange m).filter (specInCol s)) A1
        (List.nodup_cons.mpr ⟨hjstar_not, (List.nodup_finRange m).filter _⟩)
        (fun x hx => by
          cases List.mem_cons.mp hx with
          | inl h => exact h ▸ hjstar_in
          | inr h => exact hA_sub x h)
      simp only [List.length_cons, hA1_len] at hle
      show ((List.finRange m).filter (specInCol s)).length ≤ r - 1
      omega

-- Main per-circuit `F_cyc*` lower bound!
theorem Fcyc_circuit_bounds {m r : Nat} (hr : r ≥ 3) (hrm : r + 1 ≤ m)
    (s : RectSpec m r) (hk2 : 2 ≤ rectSpecCard s) (hkr : rectSpecCard s ≤ r) (hNpos : 0 < Ncirc s) :
    let a0 := ((List.finRange m).filter (fun j => missRows s j == 0)).length
    let a1 := ((List.finRange m).filter (fun j => missRows s j == 1)).length
    let fcyc := ((Ucyc m r).filter (inFcyc s)).length
    a0 + 1 ≤ Ncirc s ∧
    2 * (Ncirc s - a0) ≤ a1 ∧
    fcyc = a0 * ((1 + rectSpecCard s * (r - 1)) * r ^ (r - 1 - rectSpecCard s)) +
           a1 * r ^ (r - rectSpecCard s) ∧
    (3 ≤ rectSpecCard s ∨ Ncirc s = 1 →
      2 * Ncirc s * r ^ (r - rectSpecCard s) ≤ fcyc) ∧
    (rectSpecCard s = 2 →
      2 * Ncirc s * r ^ (r - 2) ≤ fcyc + (Ncirc s - 1) * r ^ (r - 3)) := by
  have hm : m > 0 := by omega
  intro a0 a1 fcyc
  let A := (List.finRange m).filter (specInCol s)
  let B0 := (List.finRange m).filter (fun j => missRows s j == 0)
  let B1 := (List.finRange m).filter (fun j => missRows s j == 1)
  have hN_le : Ncirc s ≤ r - 1 := Ncirc_le_r_sub_one (by omega) hrm s hk2
  -- First prove `B0 ⊆ A` and `a0 < Ncirc s`!
  have hB0_sub_A : ∀ j ∈ B0, j ∈ A := by
    intro j hj
    have h0 : missRows s j = 0 := eq_of_beq (List.mem_filter.mp hj).2
    exact List.mem_filter.mpr ⟨List.mem_finRange j, ((missRows_eq_zero_iff (by omega) hrm s j).mp h0).1⟩
  have hB0_le_A : a0 ≤ Ncirc s :=
    nodup_length_le_of_subset B0 A ((List.nodup_finRange m).filter _) hB0_sub_A
  have ha0_lt : a0 + 1 ≤ Ncirc s := by
    by_cases heq : a0 = Ncirc s
    · exfalso
      -- If `B0` and `A` have equal length and `B0 ⊆ A`, then EVERY `j ∈ A` is in `B0`, so `j - 1 ∈ A`!
      have hA_sub_B0 : ∀ j ∈ A, j ∈ B0 := fun j hj =>
        Classical.byContradiction fun hnb => by
          have hle := nodup_length_le_of_subset (j :: B0) A
            (List.nodup_cons.mpr ⟨hnb, (List.nodup_finRange m).filter _⟩)
            (fun x hx => by cases List.mem_cons.mp hx with | inl h => exact h ▸ hj | inr h => exact hB0_sub_A x h)
          simp only [List.length_cons] at hle
          have : B0.length = A.length := heq
          omega
      have hstep_A : ∀ j : Fin m, specInCol s j = true → specInCol s (cycAdd hm j (m - 1)) = true := by
        intro j hj
        have hjb : j ∈ B0 := hA_sub_B0 j (List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩)
        have h0 : missRows s j = 0 := eq_of_beq (List.mem_filter.mp hjb).2
        exact ((missRows_eq_zero_iff (by omega) hrm s j).mp h0).2
      have hA_nonempty : A ≠ [] := fun h => by
        have h0 : Ncirc s = 0 := by show A.length = 0; rw [h]; rfl
        omega
      cases hAc : A with
      | nil => exact hA_nonempty hAc
      | cons j0 _ =>
        have hj0_mem : j0 ∈ A := by rw [hAc]; exact List.mem_cons_self ..
        have hj0 : specInCol s j0 = true := (List.mem_filter.mp hj0_mem).2
        have hind : ∀ t : Nat, specInCol s (cycAdd hm j0 (t * (m - 1))) = true := by
          intro t; induction t with
          | zero => simpa [cycAdd_zero] using hj0
          | succ t ih =>
            have h1 := hstep_A _ ih
            rw [cycAdd_add] at h1
            have : t * (m - 1) + (m - 1) = (t + 1) * (m - 1) := by rw [Nat.succ_mul]
            rwa [this] at h1
        have hall : ∀ j : Fin m, specInCol s j = true := by
          intro j
          let t := cycSub j0 j
          have ht := hind t
          have heq_j : cycAdd hm j0 (t * (m - 1)) = j := by
            apply Fin.ext
            show (j0.val + t * (m - 1)) % m = j.val
            have hsum : j0.val + t * (m - 1) + t = j0.val + t * m := by
              have : t * (m - 1) + t = t * m := by
                have h1 : t * (m - 1) + t * 1 = t * (m - 1 + 1) := (Nat.mul_add t (m - 1) 1).symm
                have h2 : m - 1 + 1 = m := by omega
                rw [Nat.mul_one, h2] at h1; exact h1
              omega
            have hj0_eq : (j.val + t) % m = j0.val := congrArg Fin.val (cycAdd_cycSub hm j0 j)
            have hmod : (j0.val + t * (m - 1)) % m = j.val := by
              have hc1 : (j0.val + t * (m - 1) + t) % m = j0.val := by
                rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j0.isLt]
              -- Wait: `(x + t) % m = (j.val + t) % m` and `x < m, j.val < m` implies `x = j.val`!
              let x : Fin m := ⟨(j0.val + t * (m - 1)) % m, Nat.mod_lt _ hm⟩
              have hx : cycAdd hm x t = cycAdd hm j t := by
                apply Fin.ext
                show ((j0.val + t * (m - 1)) % m + t) % m = (j.val + t) % m
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hc1, hj0_eq]
              exact congrArg Fin.val (cycAdd_inj_left hm hx)
            exact hmod
          rwa [heq_j] at ht
        have hAm : A = List.finRange m := by
          dsimp only [A]
          rw [list_filter_eq_of_pointwise _ _ (fun _ => true) (fun j _ => hall j)]; simp
        have hNm : Ncirc s = m := by show A.length = m; rw [hAm, List.length_finRange]
        omega
    · omega
  -- Next prove `2 * (Ncirc s - a0) ≤ a1` using disjoint `B1_left ⊆ A` and `B1_right ⊆ Aᶜ`!
  let B1_left := A.filter (fun j => !specInCol s (cycAdd hm j (m - 1)))
  let A_prev := A.filter (fun j => specInCol s (cycAdd hm j (m - 1)))
  have hAprev_eq : A_prev.length = a0 := by
    have h1 : A_prev = B0 := by
      simp only [A_prev, A, B0, List.filter_filter]
      apply list_filter_eq_of_pointwise
      intro j _
      by_cases h0 : missRows s j = 0
      · have ⟨h1, h2⟩ := (missRows_eq_zero_iff (by omega) hrm s j).mp h0
        simp [h0, h1, h2]
      · have hnot : ¬ (specInCol s j = true ∧ specInCol s (cycAdd hm j (m - 1)) = true) :=
          fun h => h0 ((missRows_eq_zero_iff (by omega) hrm s j).mpr h)
        cases hj1 : specInCol s j <;> cases hj2 : specInCol s (cycAdd hm j (m - 1)) <;> simp_all
    rw [h1]
  have hleft_len : B1_left.length = Ncirc s - a0 := by
    have hsp := list_filter_compl_add A (fun j => specInCol s (cycAdd hm j (m - 1)))
    have h1 : A_prev.length + B1_left.length = A.length := hsp
    have h2 : A.length = Ncirc s := rfl
    omega
  let A_next := A.filter (fun j => specInCol s (cycAdd hm j 1))
  let B1_right_pre := A.filter (fun j => !specInCol s (cycAdd hm j 1))
  let B1_right := B1_right_pre.map (fun j => cycAdd hm j 1)
  have hAnext_eq : A_next.length = a0 := by
    let img := A_next.map (fun j => cycAdd hm j 1)
    have hnd1 : img.Nodup := nodup_map_of_inj (((List.nodup_finRange m).filter _).filter _)
      (fun a _ b _ h => cycAdd_inj_left hm h)
    have hnd2 : B0.Nodup := (List.nodup_finRange m).filter _
    have hstep_back : ∀ j : Fin m, cycAdd hm (cycAdd hm j 1) (m - 1) = j := fun j => by
      have h1m : 1 + (m - 1) = m := by omega
      rw [cycAdd_add, h1m, cycAdd_mod_self]
    have hstep_fwd : ∀ j : Fin m, cycAdd hm (cycAdd hm j (m - 1)) 1 = j := fun j => by
      have h1m : m - 1 + 1 = m := by omega
      rw [cycAdd_add, h1m, cycAdd_mod_self]
    have hsub1 : ∀ x ∈ img, x ∈ B0 := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have ⟨hjA, hj1⟩ := List.mem_filter.mp hj
      have hj_sp := (List.mem_filter.mp hjA).2
      refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
      have h0 := (missRows_eq_zero_iff (by omega) hrm s (cycAdd hm j 1)).mpr ⟨hj1, by rw [hstep_back]; exact hj_sp⟩
      simp [h0]
    have hsub2 : ∀ x ∈ B0, x ∈ img := by
      intro x hx
      have h0 : missRows s x = 0 := eq_of_beq (List.mem_filter.mp hx).2
      have ⟨hx1, hx2⟩ := (missRows_eq_zero_iff (by omega) hrm s x).mp h0
      refine List.mem_map.mpr ⟨cycAdd hm x (m - 1), ?_, hstep_fwd x⟩
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨List.mem_finRange _, hx2⟩, by rw [hstep_fwd]; exact hx1⟩
    have hle1 := nodup_length_le_of_subset img B0 hnd1 hsub1
    have hle2 := nodup_length_le_of_subset B0 img hnd2 hsub2
    have himg : img.length = A_next.length := List.length_map ..
    have ha0_eq : B0.length = a0 := rfl
    omega
  have hright_len : B1_right.length = Ncirc s - a0 := by
    have hsp := list_filter_compl_add A (fun j => specInCol s (cycAdd hm j 1))
    have h1 : A_next.length + B1_right_pre.length = A.length := hsp
    have h2 : A.length = Ncirc s := rfl
    have hmap : B1_right.length = B1_right_pre.length := List.length_map ..
    omega
  have ha1_ge : 2 * (Ncirc s - a0) ≤ a1 := by
    have hnd_l : B1_left.Nodup := ((List.nodup_finRange m).filter _).filter _
    have hnd_r : B1_right.Nodup := nodup_map_of_inj (((List.nodup_finRange m).filter _).filter _)
      (fun a _ b _ h => cycAdd_inj_left hm h)
    have hdisj : ∀ x ∈ B1_left, ∀ y ∈ B1_right, x ≠ y := by
      intro x hx y hy hxy; subst hxy
      have hx_in : specInCol s x = true := (List.mem_filter.mp (List.mem_filter.mp hx).1).2
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      have hj_not := (List.mem_filter.mp hj).2
      rw [hx_in] at hj_not; cases hj_not
    have hnd_app : (B1_left ++ B1_right).Nodup := List.nodup_append.mpr ⟨hnd_l, hnd_r, hdisj⟩
    have hsub_B1 : ∀ x ∈ B1_left ++ B1_right, x ∈ B1 := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl hxl =>
        have ⟨hxA, hxnot⟩ := List.mem_filter.mp hxl
        have hxsp := (List.mem_filter.mp hxA).2
        have hprev : specInCol s (cycAdd hm x (m - 1)) = false := by
          cases h' : specInCol s (cycAdd hm x (m - 1))
          · rfl
          · simp [h'] at hxnot
        have hm1 := missRows_eq_one_of_left (by omega) hrm s x hxsp hprev
        exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [hm1]⟩
      | inr hxr =>
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hxr
        have ⟨hjA, hjnot⟩ := List.mem_filter.mp hj
        have hjsp := (List.mem_filter.mp hjA).2
        have hnext : specInCol s (cycAdd hm j 1) = false := by
          cases h' : specInCol s (cycAdd hm j 1)
          · rfl
          · simp [h'] at hjnot
        have hm1 := missRows_eq_one_of_right (by omega) hrm s j hjsp hnext
        exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hm1]⟩
    have hle := nodup_length_le_of_subset (B1_left ++ B1_right) B1 hnd_app hsub_B1
    rw [List.length_append, hleft_len, hright_len] at hle
    show 2 * (Ncirc s - a0) ≤ B1.length; omega
  -- Exact size formula for `fcyc = ((Ucyc m r).filter (inFcyc s)).length`!
  have hfcyc_eq : fcyc = a0 * ((1 + rectSpecCard s * (r - 1)) * r ^ (r - 1 - rectSpecCard s)) +
      a1 * r ^ (r - rectSpecCard s) := by
    have hfl : fcyc = ((List.finRange m).map (fun j =>
        ((allFuncs (r - 1) r).filter (fun t => inFcyc s (j, t))).length)).sum := by
      simp only [fcyc, Ucyc, list_filter_flatMap, list_length_flatMap]
      congr 1; apply List.map_congr_left; intro j _
      rw [List.filter_map, List.length_map]; rfl
    rw [hfl]
    have hterm : ∀ j : Fin m,
        ((allFuncs (r - 1) r).filter (fun t => inFcyc s (j, t))).length =
        (if missRows s j == 0 then (1 + rectSpecCard s * (r - 1)) * r ^ (r - 1 - rectSpecCard s) else 0) +
        (if missRows s j == 1 then r ^ (r - rectSpecCard s) else 0) := by
      intro j
      cases hmj : missRows s j with
      | zero =>
        simp only [beq_self_eq_true, ite_true, show (0 == 1) = false by rfl, Bool.false_eq_true, ite_false, Nat.add_zero]
        exact count_Fcyc_slice_miss0 (by omega) (by omega) s j hmj
      | succ d =>
        cases d with
        | zero =>
          simp only [show (1 == 0) = false by rfl, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Nat.zero_add]
          exact count_Fcyc_slice_miss1 (by omega) (by omega) s j hmj (by omega)
        | succ d' =>
          simp only [show (d' + 2 == 0) = false by rfl, show (d' + 2 == 1) = false by rfl, Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro t _
          simp only [inFcyc, decide_eq_true_eq]
          have := specMissing_eq_add (by omega) (by omega) s j t
          omega
    rw [List.map_congr_left (fun j _ => hterm j), list_sum_map_add]
    have hsum_ite : ∀ (p : Fin m → Bool) (c : Nat),
        ((List.finRange m).map (fun j => if p j then c else 0)).sum =
        ((List.finRange m).filter p).length * c := by
      intro p c
      have haux : ∀ l : List (Fin m), (l.map (fun j => if p j then c else 0)).sum = (l.filter p).length * c := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih => cases hpx : p x <;> simp [hpx, ih, Nat.add_mul, Nat.add_comm]
      exact haux (List.finRange m)
    rw [hsum_ite, hsum_ite]
  -- Algebraic inequalities from `hfcyc_eq`, `ha0_lt`, `ha1_ge`!
  refine ⟨ha0_lt, ha1_ge, hfcyc_eq, ?_, ?_⟩
  · intro hcase
    cases hcase with
    | inl hk3 =>
      by_cases hkr_eq : rectSpecCard s = r
      · have ha0_0 : a0 = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro j _
          have hcard := specOnInt_card (by omega) (by omega) s j
          have hle_on : ((List.finRange (r - 1)).filter (fun u => (specOnInt hm s j u).isSome)).length ≤ r - 1 := by
            have := List.length_filter_le (fun u => (specOnInt hm s j u).isSome) (List.finRange (r - 1))
            rwa [List.length_finRange] at this
          intro heq0
          have hm0 : missRows s j = 0 := eq_of_beq heq0
          omega
        rw [hfcyc_eq, hkr_eq, Nat.sub_self, Nat.pow_zero, Nat.mul_one, Nat.mul_one, ha0_0, Nat.zero_mul, Nat.zero_add]
        rw [ha0_0, Nat.sub_zero] at ha1_ge
        exact ha1_ge
      · have hklt : rectSpecCard s ≤ r - 1 := by omega
        have hpow : r ^ (r - rectSpecCard s) = r * r ^ (r - 1 - rectSpecCard s) := by
          have : r - rectSpecCard s = (r - 1 - rectSpecCard s) + 1 := by omega
          rw [this, Nat.pow_succ, Nat.mul_comm]
        have hcoef : 2 * r ≤ 1 + rectSpecCard s * (r - 1) := by
          have : 3 * (r - 1) ≤ rectSpecCard s * (r - 1) := Nat.mul_le_mul_right (r - 1) hk3
          omega
        rw [hfcyc_eq, hpow]
        have h1 : a0 * (2 * r) ≤ a0 * (1 + rectSpecCard s * (r - 1)) := Nat.mul_le_mul_left a0 hcoef
        have h2 : 2 * (Ncirc s - a0) * r ≤ a1 * r := Nat.mul_le_mul_right r ha1_ge
        have h3 : 2 * Ncirc s * r = a0 * (2 * r) + 2 * (Ncirc s - a0) * r := by
          have hle' : a0 ≤ Ncirc s := by omega
          have hsub : 2 * (Ncirc s - a0) = 2 * Ncirc s - 2 * a0 := Nat.mul_sub_left_distrib 2 (Ncirc s) a0
          have hle2 : 2 * a0 ≤ 2 * Ncirc s := Nat.mul_le_mul_left 2 hle'
          have hmul : (2 * a0 + (2 * Ncirc s - 2 * a0)) * r = 2 * Ncirc s * r := by rw [Nat.add_sub_of_le hle2]
          rw [← hmul, Nat.add_mul, ← hsub, Nat.mul_comm a0 (2 * r), Nat.mul_right_comm 2 a0 r]
        have h4 : 2 * Ncirc s * r ≤ a0 * (1 + rectSpecCard s * (r - 1)) + a1 * r := by omega
        have h5 := Nat.mul_le_mul_right (r ^ (r - 1 - rectSpecCard s)) h4
        rw [Nat.add_mul] at h5
        simpa only [Nat.mul_assoc] using h5
    | inr hN1 =>
      have ha0_0 : a0 = 0 := by omega
      rw [hfcyc_eq, ha0_0, Nat.zero_mul, Nat.zero_add]
      rw [ha0_0, Nat.sub_zero] at ha1_ge
      exact Nat.mul_le_mul_right _ ha1_ge
  · intro hk2eq
    have hpow2 : r ^ (r - 2) = r * r ^ (r - 3) := by
      have : r - 2 = (r - 3) + 1 := by omega
      rw [this, Nat.pow_succ, Nat.mul_comm]
    have hpow1 : r - 1 - 2 = r - 3 := by omega
    rw [hfcyc_eq, hk2eq, hpow1, hpow2]
    have h2 : 2 * (Ncirc s - a0) * r ≤ a1 * r := Nat.mul_le_mul_right r ha1_ge
    have hle' : a0 ≤ Ncirc s - 1 := by omega
    have hcoef : 1 + 2 * (r - 1) = 2 * r - 1 := by omega
    rw [hcoef]
    have hlin : 2 * Ncirc s * r ≤ a0 * (2 * r - 1) + a1 * r + (Ncirc s - 1) := by
      have hsub1 : a0 * (2 * r - 1) + a0 = a0 * (2 * r) := by
        have := (Nat.mul_add a0 (2 * r - 1) 1).symm
        have h1 : 2 * r - 1 + 1 = 2 * r := by omega
        rw [Nat.mul_one, h1] at this; exact this
      have hsum : a0 * (2 * r) + 2 * (Ncirc s - a0) * r = 2 * Ncirc s * r := by
        have hle0 : a0 ≤ Ncirc s := by omega
        have hsub : 2 * (Ncirc s - a0) = 2 * Ncirc s - 2 * a0 := Nat.mul_sub_left_distrib 2 (Ncirc s) a0
        have hle2 : 2 * a0 ≤ 2 * Ncirc s := Nat.mul_le_mul_left 2 hle0
        have hmul : (2 * a0 + (2 * Ncirc s - 2 * a0)) * r = 2 * Ncirc s * r := by rw [Nat.add_sub_of_le hle2]
        rw [← hmul, Nat.add_mul, ← hsub, Nat.mul_comm a0 (2 * r), Nat.mul_right_comm 2 a0 r]
      omega
    have hmul := Nat.mul_le_mul_right (r ^ (r - 3)) hlin
    rw [Nat.add_mul, Nat.add_mul] at hmul
    simpa only [Nat.mul_assoc] using hmul

-- Helper: general `permTwoCirc` mapping two distinct offsets `s₀ ≠ s₁` to distinct values `v₀ ≠ v₁`!
def permTwoCirc {r : Nat} (s₀ s₁ v₀ v₁ : Fin r) : Fin r → Fin r :=
  let f₁ := swapVal s₀ v₀
  fun x => swapVal (f₁ s₁) v₁ (f₁ x)

theorem permTwoCirc_spec {r : Nat} {s₀ s₁ v₀ v₁ : Fin r} (hs : s₀ ≠ s₁) (hv : v₀ ≠ v₁) :
    isInjB r (permTwoCirc s₀ s₁ v₀ v₁) = true ∧
    permTwoCirc s₀ s₁ v₀ v₁ s₀ = v₀ ∧
    permTwoCirc s₀ s₁ v₀ v₁ s₁ = v₁ := by
  let f₁ := swapVal s₀ v₀
  have hf1_0 : f₁ s₀ = v₀ := by simp [f₁, swapVal]
  have hf1_1_ne : f₁ s₁ ≠ v₀ := fun h => hs.symm (swapVal_inj s₀ v₀ (h.trans hf1_0.symm))
  refine ⟨isInjB_comp_swapVal (f₁ s₁) v₁ (isInjB_swapVal s₀ v₀), ?_, ?_⟩
  · show swapVal (f₁ s₁) v₁ (f₁ s₀) = v₀
    rw [hf1_0]
    simp [swapVal, beq_fin_false_of_ne hf1_1_ne.symm, beq_fin_false_of_ne hv]
  · show swapVal (f₁ s₁) v₁ (f₁ s₁) = v₁
    simp [swapVal]

-- Given two disjoint circuits in distinct columns `j₀ ≠ j₁`, build `p₀ ∈ rectArrs m r` with `2 ≤ circBadColCount M p₀`!
theorem exists_p0_ge_two_of_disjoint_circuits {m r : Nat} (hr : r ≥ 2) (hrm : r ≤ m)
    (M : Matroid (m * r) r)
    {s₀ s₁ : RectSpec m r} (hc0 : M.isCircuit (rectSpecToSub s₀)) (hc1 : M.isCircuit (rectSpecToSub s₁))
    {j₀ j₁ : Fin m} (hj : j₀ ≠ j₁)
    (hin0 : specInCol s₀ j₀ = true) (hin1 : specInCol s₁ j₁ = true)
    (hdisj : ∀ i : Fin m, ∀ v : Fin r, s₀ i = some v → s₁ i ≠ some v) :
    ∃ p₀ ∈ rectArrs m r, 2 ≤ circBadColCount M p₀ := by
  have hm : m > 0 := by omega
  have hrow_perm : ∀ i : Fin m, ∃ π : Fin r → Fin r,
      isInjB r π = true ∧
      (∀ v, s₀ i = some v → ∀ hd : cycSub i j₀ < r, π ⟨cycSub i j₀, hd⟩ = v) ∧
      (∀ v, s₁ i = some v → ∀ hd : cycSub i j₁ < r, π ⟨cycSub i j₁, hd⟩ = v) := by
    intro i
    cases h0 : s₀ i with
    | none =>
      cases h1 : s₁ i with
      | none =>
        exact ⟨id, (isInjB_iff _).mpr (fun _ _ h => h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      | some v₁ =>
        have hd1 : cycSub i j₁ < r := (specInCol_iff s₁ j₁).mp hin1 i (by simp [h1])
        let off1 : Fin r := ⟨cycSub i j₁, hd1⟩
        refine ⟨swapVal off1 v₁, isInjB_swapVal off1 v₁, (fun _ h => nomatch h), fun v hv hd => ?_⟩
        have hvv : v = v₁ := Option.some.inj hv.symm
        have hoff : (⟨cycSub i j₁, hd⟩ : Fin r) = off1 := rfl
        rw [hoff, hvv]; simp [swapVal]
    | some v₀ =>
      have hd0 : cycSub i j₀ < r := (specInCol_iff s₀ j₀).mp hin0 i (by simp [h0])
      let off0 : Fin r := ⟨cycSub i j₀, hd0⟩
      cases h1 : s₁ i with
      | none =>
        refine ⟨swapVal off0 v₀, isInjB_swapVal off0 v₀, fun v hv hd => ?_, (fun _ h => nomatch h)⟩
        have hvv : v = v₀ := Option.some.inj hv.symm
        have hoff : (⟨cycSub i j₀, hd⟩ : Fin r) = off0 := rfl
        rw [hoff, hvv]; simp [swapVal]
      | some v₁ =>
        have hd1 : cycSub i j₁ < r := (specInCol_iff s₁ j₁).mp hin1 i (by simp [h1])
        let off1 : Fin r := ⟨cycSub i j₁, hd1⟩
        have hoff_ne : off0 ≠ off1 := fun h =>
          hj (cycSub_inj_right hm (congrArg Fin.val h))
        have hv_ne : v₀ ≠ v₁ := fun h => hdisj i v₀ h0 (h ▸ h1)
        have hspec := permTwoCirc_spec hoff_ne hv_ne
        refine ⟨permTwoCirc off0 off1 v₀ v₁, hspec.1, fun v hv hd => ?_, fun v hv hd => ?_⟩
        · have hvv : v = v₀ := Option.some.inj hv.symm
          have hoff : (⟨cycSub i j₀, hd⟩ : Fin r) = off0 := rfl
          rw [hoff, hvv]; exact hspec.2.1
        · have hvv : v = v₁ := Option.some.inj hv.symm
          have hoff : (⟨cycSub i j₁, hd⟩ : Fin r) = off1 := rfl
          rw [hoff, hvv]; exact hspec.2.2
  let p₀ : Fin m → Fin r → Fin r := fun i => Classical.choose (hrow_perm i)
  have hp₀_mem : p₀ ∈ rectArrs m r :=
    allMaps_mem_of_pointwise (allPerms r) m p₀ (fun i =>
      (mem_allPerms_iff (p₀ i)).mpr (Classical.choose_spec (hrow_perm i)).1)
  have hsub0 : isSub (rectSpecToSub s₀) (circCol p₀ j₀) := by
    rw [isSub_rectSpec_circCol_iff (by omega) s₀ p₀ j₀ hin0]
    refine List.all_eq_true.mpr (fun i _ => ?_)
    cases h0 : s₀ i with
    | none => rfl
    | some v =>
      have hd : cycSub i j₀ < r := (specInCol_iff s₀ j₀).mp hin0 i (by simp [h0])
      simp only [hd, dite_true]
      dsimp only [p₀]
      rw [(Classical.choose_spec (hrow_perm i)).2.1 v h0 hd]; simp
  have hsub1 : isSub (rectSpecToSub s₁) (circCol p₀ j₁) := by
    rw [isSub_rectSpec_circCol_iff (by omega) s₁ p₀ j₁ hin1]
    refine List.all_eq_true.mpr (fun i _ => ?_)
    cases h1 : s₁ i with
    | none => rfl
    | some v =>
      have hd : cycSub i j₁ < r := (specInCol_iff s₁ j₁).mp hin1 i (by simp [h1])
      simp only [hd, dite_true]
      dsimp only [p₀]
      rw [(Classical.choose_spec (hrow_perm i)).2.2 v h1 hd]; simp
  have hnb0 : ¬ M.isBasis (circCol p₀ j₀) := fun hb => hc0.1 ⟨circCol p₀ j₀, hb, hsub0⟩
  have hnb1 : ¬ M.isBasis (circCol p₀ j₁) := fun hb => hc1.1 ⟨circCol p₀ j₁, hb, hsub1⟩
  refine ⟨p₀, hp₀_mem, ?_⟩
  classical
  let lbad := (List.finRange m).filter (fun j => !decide (M.isBasis (circCol p₀ j)))
  have h0in : j₀ ∈ lbad := List.mem_filter.mpr ⟨List.mem_finRange j₀, by simp [hnb0]⟩
  have h1in : j₁ ∈ lbad := List.mem_filter.mpr ⟨List.mem_finRange j₁, by simp [hnb1]⟩
  have hle := nodup_length_le_of_subset [j₀, j₁] lbad
    (by simp [List.nodup_cons, hj])
    (fun x hx => by
      cases List.mem_cons.mp hx with
      | inl h => exact h ▸ h0in
      | inr h => exact (List.mem_singleton.mp h) ▸ h1in)
  change 2 ≤ lbad.length
  exact hle

-- ============================================================================
-- SECTION 9: THEOREM 2b (`rota_copaving_circulant_core` & `rota_copaving_circulant`)
-- ============================================================================

-- Helper: sum of disjoint filter sizes in `Ucyc m r` is `≤ (Ucyc m r).length`!
theorem sum_filter_le_of_disjoint {α β : Type} [DecidableEq α]
    (U : List α) (hndU : U.Nodup) (cs : List β) (hndC : cs.Nodup)
    (P : β → α → Bool)
    (hdisj : ∀ b₁ ∈ cs, ∀ b₂ ∈ cs, b₁ ≠ b₂ → ∀ x ∈ U, ¬ (P b₁ x = true ∧ P b₂ x = true)) :
    (cs.map (fun b => (U.filter (P b)).length)).sum ≤ U.length ∧
    ((cs.map (fun b => (U.filter (P b)).length)).sum = U.length →
      ∀ x ∈ U, ∃ b ∈ cs, P b x = true) := by
  let flat := cs.flatMap (fun b => U.filter (P b))
  have hnd_flat : flat.Nodup := by
    apply nodup_flatMap_disjoint hndC
    · intro b _; exact hndU.filter _
    · intro b₁ hb₁ b₂ hb₂ hne x h1 h2
      exact hdisj b₁ hb₁ b₂ hb₂ hne x (List.mem_filter.mp h1).1
        ⟨(List.mem_filter.mp h1).2, (List.mem_filter.mp h2).2⟩
  have hsub : ∀ x ∈ flat, x ∈ U := fun x hx => by
    obtain ⟨b, _, hxb⟩ := List.mem_flatMap.mp hx
    exact (List.mem_filter.mp hxb).1
  have hlen_flat : flat.length = (cs.map (fun b => (U.filter (P b)).length)).sum :=
    list_length_flatMap cs (fun b => U.filter (P b))
  have hle : flat.length ≤ U.length := nodup_length_le_of_subset flat U hnd_flat hsub
  refine ⟨hlen_flat ▸ hle, ?_⟩
  intro heq x hxU
  have hx_flat : x ∈ flat :=
    Classical.byContradiction fun hnf => by
      have hle' := nodup_length_le_of_subset (x :: flat) U
        (List.nodup_cons.mpr ⟨hnf, hnd_flat⟩)
        (fun y hy => by cases List.mem_cons.mp hy with | inl h => exact h ▸ hxU | inr h => exact hsub y h)
      simp only [List.length_cons] at hle'
      omega
  obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hx_flat
  exact ⟨b, hb, (List.mem_filter.mp hxb).2⟩

-- Helper: in a copaving matroid of rank `r ≥ 3`, there is AT MOST ONE circuit of size 2!
theorem copaving_at_most_one_two_circuit {m r : Nat} (hr : r ≥ 3) (hrm : r + 1 ≤ m)
    (M : Matroid (m * r) r) (hcop : M.isCopaving)
    {s₁ s₂ : RectSpec m r} (hc1 : M.isCircuit (rectSpecToSub s₁)) (hc2 : M.isCircuit (rectSpecToSub s₂))
    (hk1 : rectSpecCard s₁ = 2) (hk2 : rectSpecCard s₂ = 2) :
    s₁ = s₂ := by
  classical
  exact Classical.byContradiction fun hne => by
    have hrlt : r < m * r := by
      have : 2 * r ≤ m * r := Nat.mul_le_mul_right r (by omega)
      omega
    have hge := M.copaving_circuit_union_ge hrlt hcop hc1 hc2 (fun h => hne (rectSpecToSub_inj h))
    have hu := subCard_union_add_inter (rectSpecToSub s₁) (rectSpecToSub s₂)
    rw [subCard_rectSpecToSub (by omega), subCard_rectSpecToSub (by omega)] at hu
    omega

-- Helper: every `s ∈ rectCircuits M` has `2 ≤ rectSpecCard s ≤ r`!
theorem rectCircuits_card_bounds {m r : Nat} (hr : r ≥ 2) (hrm : r ≤ m)
    (M : Matroid (m * r) r) (hll : M.isLoopless)
    {s : RectSpec m r} (hs : s ∈ rectCircuits M) :
    2 ≤ rectSpecCard s ∧ rectSpecCard s ≤ r := by
  have ⟨hcirc, hNpos⟩ := (mem_rectCircuits_iff M s).mp hs
  have hge2 : 2 ≤ rectSpecCard s := by
    have := M.circuit_card_ge_two hll hcirc
    rwa [subCard_rectSpecToSub (by omega)] at this
  have hle_r : rectSpecCard s ≤ r := by
    have hne : (List.finRange m).filter (specInCol s) ≠ [] := fun h => by
      have : Ncirc s = 0 := by show ((List.finRange m).filter (specInCol s)).length = 0; rw [h]; rfl
      omega
    cases hfl : (List.finRange m).filter (specInCol s) with
    | nil => exact absurd hfl hne
    | cons j _ =>
      have hj_mem : j ∈ (List.finRange m).filter (specInCol s) := by rw [hfl]; exact List.mem_cons_self ..
      have hsin : specInCol s j = true := (List.mem_filter.mp hj_mem).2
      let lsome := (List.finRange m).filter (fun i => (s i).isSome)
      let f : Fin m → Nat := fun i => cycSub i j
      have hnd : (lsome.map f).Nodup :=
        nodup_map_of_inj ((List.nodup_finRange m).filter _) (fun a _ b _ hab => by
          have h1 := cycAdd_cycSub (by omega : m > 0) a j
          have h2 := cycAdd_cycSub (by omega : m > 0) b j
          dsimp only [f] at hab; rw [← h1, ← h2, hab])
      have hsub : ∀ x ∈ lsome.map f, x ∈ (List.finRange r).map Fin.val := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
        have hd : cycSub i j < r := (specInCol_iff s j).mp hsin i (List.mem_filter.mp hi).2
        exact List.mem_map.mpr ⟨⟨cycSub i j, hd⟩, List.mem_finRange _, rfl⟩
      have hle := nodup_length_le_of_subset (lsome.map f) ((List.finRange r).map Fin.val) hnd hsub
      simpa [rectSpecCard, lsome] using hle
  exact ⟨hge2, hle_r⟩

-- UNIFIED CIRCULANT CORE THEOREM (Theorem 2b core):
-- Works for ALL `r ≥ 3`, ALL `r + 1 ≤ m ≤ 2 * r`, assuming only that at `m = 2 * r`,
-- any rainbow 2-circuit has `Ncirc s ≤ 1`!
theorem rota_copaving_circulant_core {m r : Nat} (hr : r ≥ 3) (hlo : r + 1 ≤ m) (hhi : m ≤ 2 * r)
    (M : Matroid (m * r) r) (hcop : M.isCopaving) (hll : M.isLoopless)
    (h2circ : m = 2 * r → ∀ s ∈ rectCircuits M, rectSpecCard s = 2 → Ncirc s ≤ 1) :
    ∃ p : Fin m → Fin r → Fin r,
      (∀ i : Fin m, IsBijective (p i)) ∧
      (∀ j : Fin m, M.isBasis (circCol p j)) := by
  have hm : m > 0 := by omega
  have hrpos : r > 0 := by omega
  let cs := rectCircuits M
  let W : RectSpec m r → Nat := fun s => Ncirc s * r ^ (r - rectSpecCard s)
  let F : RectSpec m r → Nat := fun s => ((Ucyc m r).filter (inFcyc s)).length
  have hQpos : 0 < r ^ (m - r) * (permSlotCount r hrpos) ^ m :=
    Nat.mul_pos (Nat.pow_pos hrpos) (Nat.pow_pos (permSlotCount_pos hrpos))
  -- Helper to extract solution from `p ∈ rectArrs m r` with `circBadColCount M p = 0`!
  have finish : ∀ p ∈ rectArrs m r, circBadColCount M p = 0 →
      ∃ p' : Fin m → Fin r → Fin r, (∀ i, IsBijective (p' i)) ∧ (∀ j, M.isBasis (circCol p' j)) := by
    intro p hp hz
    refine ⟨p, ?_, ?_⟩
    · intro i
      have hpi : p i ∈ allPerms r := by
        have hmem_map : ∀ (k : Nat) (f : Fin k → (Fin r → Fin r)),
            f ∈ allMaps (allPerms r) k → ∀ idx, f idx ∈ allPerms r := by
          intro k; induction k with
          | zero => intro _ _ idx; exact Fin.elim0 idx
          | succ k ihk =>
            intro f hf idx
            obtain ⟨a, ha, hrest⟩ := List.mem_flatMap.mp hf
            obtain ⟨g, hg, heq⟩ := List.mem_map.mp hrest
            subst heq
            cases iv : idx.val with
            | zero =>
              have hi0 : idx = ⟨0, Nat.succ_pos k⟩ := Fin.ext iv
              rw [hi0, consFin_zero_mk]; exact ha
            | succ t =>
              have ht : t < k := by have := idx.isLt; omega
              have his : idx = (⟨t, ht⟩ : Fin k).succ := Fin.ext (by simp [Fin.succ, iv])
              rw [his, consFin_succ]; exact ihk g hg ⟨t, ht⟩
        exact hmem_map m p hp i
      exact isBijective_of_inj_fin ((isInjB_iff (p i)).mp ((mem_allPerms_iff (p i)).mp hpi))
    · intro j
      classical
      exact Classical.byContradiction fun hnb => by
        have hjmem : j ∈ (List.finRange m).filter (fun j => !decide (M.isBasis (circCol p j))) :=
          List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hnb]⟩
        have hpos' : 0 < circBadColCount M p := List.length_pos_of_mem hjmem
        omega
  -- Global disjointness of `F_cyc*` across `cs = rectCircuits M`!
  classical
  have hpack := sum_filter_le_of_disjoint (Ucyc m r) (Ucyc_nodup m r) cs (rectCircuits_nodup M) inFcyc
    (fun s₁ hs₁ s₂ hs₂ hne jt _ =>
      inFcyc_disjoint (by omega) hlo M hcop ((mem_rectCircuits_iff M s₁).mp hs₁).1
        ((mem_rectCircuits_iff M s₂).mp hs₂).1 hne jt)
  have hsumF_le : (cs.map F).sum ≤ m * r ^ (r - 1) := by
    have := hpack.1; rwa [Ucyc_length] at this
  -- Case 1: `m < 2 * r` (STRICT inequality `< r ^ r`!)
  by_cases hmlt : m < 2 * r
  · have hsumW_lt : (cs.map W).sum < r ^ r := by
      -- Split `cs` into circuits of size 2 (at most 1!) and circuits of size ≥ 3!
      have h2sum : 2 * (cs.map W).sum < 2 * r ^ r := by
        have h2W : 2 * (cs.map W).sum = (cs.map (fun s => 2 * W s)).sum :=
          (list_sum_map_mul_left cs 2 W).symm
        rw [h2W]
        -- Check whether there is a 2-circuit in `cs`!
        by_cases hex2 : ∃ s0 ∈ cs, rectSpecCard s0 = 2
        · obtain ⟨s0, hs0, hk0⟩ := hex2
          have hN0_le : Ncirc s0 ≤ r - 1 := Ncirc_le_r_sub_one (by omega) hlo s0 (by omega)
          have hN0_pos : 0 < Ncirc s0 := ((mem_rectCircuits_iff M s0).mp hs0).2
          have hpt : ∀ s ∈ cs, 2 * W s ≤ F s + (if s = s0 then (r - 2) * r ^ (r - 3) else 0) := by
            intro s hs
            have ⟨hk2, hkr⟩ := rectCircuits_card_bounds (by omega) (by omega) M hll hs
            have hNpos := ((mem_rectCircuits_iff M s).mp hs).2
            have hb := Fcyc_circuit_bounds hr hlo s hk2 hkr hNpos
            by_cases hss0 : s = s0
            · subst hss0
              simp only [ite_true]
              have h1 := hb.2.2.2.2 hk0
              have h2 : (Ncirc s - 1) * r ^ (r - 3) ≤ (r - 2) * r ^ (r - 3) :=
                Nat.mul_le_mul_right _ (by omega)
              dsimp only [W, F]; rw [hk0]; rw [Nat.mul_assoc] at h1; omega
            · simp only [hss0, ite_false, Nat.add_zero]
              have hk3 : 3 ≤ rectSpecCard s := by
                by_cases h2 : rectSpecCard s = 2
                · exfalso
                  exact hss0 (copaving_at_most_one_two_circuit hr hlo M hcop
                    ((mem_rectCircuits_iff M s).mp hs).1 ((mem_rectCircuits_iff M s0).mp hs0).1 h2 hk0)
                · omega
              have h1 := hb.2.2.2.1 (Or.inl hk3)
              dsimp only [W, F]; rw [Nat.mul_assoc] at h1; exact h1
          have hsum_le := list_sum_map_le cs (fun s => 2 * W s)
            (fun s => F s + (if s = s0 then (r - 2) * r ^ (r - 3) else 0)) hpt
          rw [list_sum_map_add] at hsum_le
          have hind_eq : (cs.map (fun s => if s = s0 then (r - 2) * r ^ (r - 3) else 0)).sum =
              (r - 2) * r ^ (r - 3) := by
            have haux : ∀ l : List (RectSpec m r), l.Nodup → s0 ∈ l →
                (l.map (fun s => if s = s0 then (r - 2) * r ^ (r - 3) else 0)).sum = (r - 2) * r ^ (r - 3) := by
              intro l hnd hmem; induction l with
              | nil => cases hmem
              | cons a t ih =>
                have ⟨hnat, hndt⟩ := List.nodup_cons.mp hnd
                cases List.mem_cons.mp hmem with
                | inl h =>
                  subst h
                  have h0 : (t.map (fun s => if s = s0 then (r - 2) * r ^ (r - 3) else 0)).sum = 0 := by
                    have haux0 : ∀ l' : List (RectSpec m r), s0 ∉ l' →
                        (l'.map (fun s => if s = s0 then (r - 2) * r ^ (r - 3) else 0)).sum = 0 := by
                      intro l' hna; induction l' with
                      | nil => rfl
                      | cons x xs ihx =>
                        have hxa : x ≠ s0 := fun h => hna (h ▸ List.mem_cons_self ..)
                        simp [hxa, ihx (fun h => hna (List.mem_cons_of_mem _ h))]
                    exact haux0 t hnat
                  simp [h0]
                | inr h =>
                  have ha : a ≠ s0 := fun heq => hnat (heq ▸ h)
                  simp [ha, ih hndt h]
            exact haux cs (rectCircuits_nodup M) hs0
          rw [hind_eq] at hsum_le
          have hm_le : m * r ^ (r - 1) ≤ (2 * r - 1) * r ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
          have hpow1 : r ^ (r - 1) = r * r * r ^ (r - 3) := by
            have h1 : r - 1 = (r - 3) + 2 := by omega
            rw [h1, Nat.pow_add, Nat.pow_two, Nat.mul_comm]
          have hpow2 : r ^ r = r * r ^ (r - 1) := by
            have h1 : r = (r - 1) + 1 := by omega
            calc r ^ r = r ^ ((r - 1) + 1) := by rw [← h1]
              _ = r ^ (r - 1) * r := Nat.pow_succ r (r - 1)
              _ = r * r ^ (r - 1) := Nat.mul_comm _ _
          have hstrict : (2 * r - 1) * r ^ (r - 1) + (r - 2) * r ^ (r - 3) < 2 * r ^ r := by
            have h2r : 2 * r ^ r = (2 * r - 1) * r ^ (r - 1) + r ^ (r - 1) := by
              rw [hpow2, ← Nat.mul_assoc]
              have h1 : 2 * r = (2 * r - 1) + 1 := by omega
              calc (2 * r) * r ^ (r - 1) = ((2 * r - 1) + 1) * r ^ (r - 1) := by rw [← h1]
                _ = (2 * r - 1) * r ^ (r - 1) + 1 * r ^ (r - 1) := Nat.add_mul _ _ _
                _ = (2 * r - 1) * r ^ (r - 1) + r ^ (r - 1) := by rw [Nat.one_mul]
            rw [h2r, hpow1]
            have hlt_coef : r - 2 < r * r := by
              have : 3 * r ≤ r * r := Nat.mul_le_mul_right r hr
              omega
            have hpos3 : 0 < r ^ (r - 3) := Nat.pow_pos hrpos
            have := Nat.mul_lt_mul_of_pos_right hlt_coef hpos3
            omega
          omega
        · -- No 2-circuit in `cs`!
          have hpt : ∀ s ∈ cs, 2 * W s ≤ F s := by
            intro s hs
            have ⟨hk2, hkr⟩ := rectCircuits_card_bounds (by omega) (by omega) M hll hs
            have hNpos := ((mem_rectCircuits_iff M s).mp hs).2
            have hk3 : 3 ≤ rectSpecCard s := by
              by_cases h2 : rectSpecCard s = 2
              · exact absurd ⟨s, hs, h2⟩ hex2
              · omega
            have hb := (Fcyc_circuit_bounds hr hlo s hk2 hkr hNpos).2.2.2.1 (Or.inl hk3)
            dsimp only [W, F]; rw [Nat.mul_assoc] at hb; exact hb
          have hsum_le := list_sum_map_le cs (fun s => 2 * W s) F hpt
          have hpow2 : 2 * r ^ r = (2 * r) * r ^ (r - 1) := by
            have h1 : r = (r - 1) + 1 := by omega
            calc 2 * r ^ r = 2 * r ^ ((r - 1) + 1) := by rw [← h1]
              _ = 2 * (r ^ (r - 1) * r) := by rw [Nat.pow_succ]
              _ = (2 * r) * r ^ (r - 1) := by rw [Nat.mul_comm (r ^ (r - 1)) r, ← Nat.mul_assoc]
          have hlt_m : m * r ^ (r - 1) < (2 * r) * r ^ (r - 1) :=
            Nat.mul_lt_mul_of_pos_right hmlt (Nat.pow_pos hrpos)
          omega
      omega
    have hsum_bad_lt : ((rectArrs m r).map (circBadColCount M)).sum < (rectArrs m r).length := by
      have hle := sum_circBadColCount_le hrpos (by omega) M
      have hlen := rectArrs_length (m := m) hrpos
      have hpow : r ^ r * (r ^ (m - r) * (permSlotCount r hrpos) ^ m) = r ^ m * (permSlotCount r hrpos) ^ m := by
        rw [← Nat.mul_assoc, ← Nat.pow_add]
        have : r + (m - r) = m := by omega
        rw [this]
      have hlt' : (cs.map W).sum * (r ^ (m - r) * (permSlotCount r hrpos) ^ m) <
          r ^ r * (r ^ (m - r) * (permSlotCount r hrpos) ^ m) :=
        Nat.mul_lt_mul_of_pos_right hsumW_lt hQpos
      rw [hpow, ← hlen] at hlt'
      exact Nat.lt_of_le_of_lt hle hlt'
    obtain ⟨p, hp, hz⟩ := exists_zero_of_sum_lt (rectArrs m r) (circBadColCount M) hsum_bad_lt
    exact finish p hp hz
  -- Case 2: `m = 2 * r`!
  · have hm_eq : m = 2 * r := by omega
    -- Every circuit `s ∈ cs` satisfies `2 * W s ≤ F s` (using `h2circ` for size-2 circuits)!
    have hpt : ∀ s ∈ cs, 2 * W s ≤ F s := by
      intro s hs
      have ⟨hk2, hkr⟩ := rectCircuits_card_bounds (by omega) (by omega) M hll hs
      have hNpos := ((mem_rectCircuits_iff M s).mp hs).2
      have hcase : 3 ≤ rectSpecCard s ∨ Ncirc s = 1 := by
        by_cases h2 : rectSpecCard s = 2
        · have := h2circ hm_eq s hs h2; exact Or.inr (by omega)
        · exact Or.inl (by omega)
      have hb := (Fcyc_circuit_bounds hr hlo s hk2 hkr hNpos).2.2.2.1 hcase
      dsimp only [W, F]; rw [Nat.mul_assoc] at hb; exact hb
    have hsum2W_le_F : (cs.map (fun s => 2 * W s)).sum ≤ (cs.map F).sum :=
      list_sum_map_le cs (fun s => 2 * W s) F hpt
    have hpow2r : m * r ^ (r - 1) = 2 * r ^ r := by
      rw [hm_eq, Nat.mul_assoc]
      have h1 : r = (r - 1) + 1 := by omega
      congr 1
      calc r * r ^ (r - 1) = r ^ (r - 1) * r := Nat.mul_comm _ _
        _ = r ^ ((r - 1) + 1) := (Nat.pow_succ r (r - 1)).symm
        _ = r ^ r := by rw [← h1]
    have hsumW_le : (cs.map W).sum ≤ r ^ r := by
      have h2W : 2 * (cs.map W).sum = (cs.map (fun s => 2 * W s)).sum :=
        (list_sum_map_mul_left cs 2 W).symm
      omega
    -- Subcase 2a: strict `< r ^ r`!
    by_cases hlt : (cs.map W).sum < r ^ r
    · have hsum_bad_lt : ((rectArrs m r).map (circBadColCount M)).sum < (rectArrs m r).length := by
        have hle := sum_circBadColCount_le hrpos (by omega) M
        have hlen := rectArrs_length (m := m) hrpos
        have hpow : r ^ r * (r ^ (m - r) * (permSlotCount r hrpos) ^ m) = r ^ m * (permSlotCount r hrpos) ^ m := by
          have hadd : r + (m - r) = m := by omega
          rw [← Nat.mul_assoc, ← Nat.pow_add, hadd]
        have hlt' := Nat.mul_lt_mul_of_pos_right hlt hQpos
        rw [hpow, ← hlen] at hlt'
        exact Nat.lt_of_le_of_lt hle hlt'
      obtain ⟨p, hp, hz⟩ := exists_zero_of_sum_lt (rectArrs m r) (circBadColCount M) hsum_bad_lt
      exact finish p hp hz
    -- Subcase 2b: EXACT EQUALITY `(cs.map W).sum = r ^ r`!
    · have hWeq : (cs.map W).sum = r ^ r := by omega
      have hFeq : (cs.map F).sum = (Ucyc m r).length := by
        have h2W : 2 * (cs.map W).sum = (cs.map (fun s => 2 * W s)).sum :=
          (list_sum_map_mul_left cs 2 W).symm
        rw [Ucyc_length]; omega
      -- Every `(j, t) ∈ Ucyc m r` is covered by some `s ∈ cs`, AND every `s ∈ cs` has `2 * W s = F s`!
      have hcover : ∀ jt ∈ Ucyc m r, ∃ s ∈ cs, inFcyc s jt = true := hpack.2 hFeq
      have htight : ∀ s ∈ cs, 2 * W s = F s := by
        intro s hs
        exact Classical.byContradiction fun hne => by
          have hlt_s : 2 * W s < F s := by have := hpt s hs; omega
          have hstrict := list_sum_map_lt cs (fun s => 2 * W s) F hpt s hs hlt_s
          have h2W : 2 * (cs.map W).sum = (cs.map (fun s => 2 * W s)).sum :=
            (list_sum_map_mul_left cs 2 W).symm
          rw [Ucyc_length] at hFeq; omega
      -- Deduce from `htight` that EVERY `s ∈ cs` has `a0(s) = 0` AND every `j` with `missRows s j = 1`
      -- satisfies `specInCol s j = true ∨ specInCol s (cycAdd hm j (m - 1)) = true`!
      have htight_struct : ∀ s ∈ cs,
          (∀ j : Fin m, missRows s j ≠ 0) ∧
          (∀ j : Fin m, missRows s j = 1 →
            specInCol s j = true ∨ specInCol s (cycAdd hm j (m - 1)) = true) := by
        intro s hs
        have ⟨hk2, hkr⟩ := rectCircuits_card_bounds (by omega) (by omega) M hll hs
        have hNpos := ((mem_rectCircuits_iff M s).mp hs).2
        have hb := Fcyc_circuit_bounds hr hlo s hk2 hkr hNpos
        have hts : 2 * Ncirc s * r ^ (r - rectSpecCard s) = F s := by
          have := htight s hs; dsimp only [W] at this; rw [← Nat.mul_assoc] at this; exact this
        -- First show `a0 = 0`!
        have ha0_zero : ((List.finRange m).filter (fun j => missRows s j == 0)).length = 0 := by
          by_cases h2 : rectSpecCard s = 2
          · have hN1 : Ncirc s ≤ 1 := h2circ hm_eq s hs h2
            have := hb.1; omega
          · by_cases hkr_eq : rectSpecCard s = r
            · rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro j _ h0
              have hm0 : missRows s j = 0 := eq_of_beq h0
              have hcard := specOnInt_card (by omega) (by omega) s j
              have hle_on : ((List.finRange (r - 1)).filter (fun u => (specOnInt hm s j u).isSome)).length ≤ r - 1 := by
                have := List.length_filter_le (fun u => (specOnInt hm s j u).isSome) (List.finRange (r - 1))
                rwa [List.length_finRange] at this
              omega
            · -- `3 ≤ k ≤ r - 1`: if `a0 ≥ 1`, `1 + k*(r-1) > 2*r` gives `2*W s < F s`, contradiction!
              by_cases ha0_pos : 0 < ((List.finRange m).filter (fun j => missRows s j == 0)).length
              · exfalso
                let a0 := ((List.finRange m).filter (fun j => missRows s j == 0)).length
                let a1 := ((List.finRange m).filter (fun j => missRows s j == 1)).length
                have hpow : r ^ (r - rectSpecCard s) = r * r ^ (r - 1 - rectSpecCard s) := by
                  have : r - rectSpecCard s = (r - 1 - rectSpecCard s) + 1 := by omega
                  rw [this, Nat.pow_succ, Nat.mul_comm]
                have hcoef : 2 * r + 1 ≤ 1 + rectSpecCard s * (r - 1) := by
                  have : 3 * (r - 1) ≤ rectSpecCard s * (r - 1) := Nat.mul_le_mul_right (r - 1) (by omega)
                  omega
                have h1 : a0 * (2 * r) + 1 ≤ a0 * (1 + rectSpecCard s * (r - 1)) := by
                  have := Nat.mul_le_mul_left a0 hcoef
                  rw [Nat.mul_add, Nat.mul_one] at this; omega
                have h2 : 2 * (Ncirc s - a0) * r ≤ a1 * r := Nat.mul_le_mul_right r hb.2.1
                have h3 : 2 * Ncirc s * r = a0 * (2 * r) + 2 * (Ncirc s - a0) * r := by
                  have hle' : a0 ≤ Ncirc s := by have := hb.1; omega
                  have hsub : 2 * (Ncirc s - a0) = 2 * Ncirc s - 2 * a0 := Nat.mul_sub_left_distrib 2 (Ncirc s) a0
                  have hle2 : 2 * a0 ≤ 2 * Ncirc s := Nat.mul_le_mul_left 2 hle'
                  have hmul : (2 * a0 + (2 * Ncirc s - 2 * a0)) * r = 2 * Ncirc s * r := by rw [Nat.add_sub_of_le hle2]
                  rw [← hmul, Nat.add_mul, ← hsub, Nat.mul_comm a0 (2 * r), Nat.mul_right_comm 2 a0 r]
                have h4 : 2 * Ncirc s * r < a0 * (1 + rectSpecCard s * (r - 1)) + a1 * r := by omega
                have h5 := Nat.mul_lt_mul_of_pos_right h4 (Nat.pow_pos (a := r) hrpos (n := r - 1 - rectSpecCard s))
                rw [Nat.add_mul] at h5
                have hfeq := hb.2.2.1
                rw [hpow] at hfeq hts
                have hfeq' : F s = a0 * (1 + rectSpecCard s * (r - 1)) * r ^ (r - 1 - rectSpecCard s) +
                    a1 * r * r ^ (r - 1 - rectSpecCard s) := by
                  simpa only [Nat.mul_assoc] using hfeq
                have hts' : 2 * Ncirc s * r * r ^ (r - 1 - rectSpecCard s) = F s := by
                  simpa only [Nat.mul_assoc] using hts
                omega
              · omega
        have hno0 : ∀ j : Fin m, missRows s j ≠ 0 := by
          intro j h0
          have hj : j ∈ (List.finRange m).filter (fun j => missRows s j == 0) :=
            List.mem_filter.mpr ⟨List.mem_finRange j, by simp [h0]⟩
          have := List.length_pos_of_mem hj; omega
        -- Now from `a0 = 0`, `F s = a1 * r ^ (r - k)` and `F s = 2 * Ncirc s * r ^ (r - k)`, so `a1 = 2 * Ncirc s`!
        have ha1_eq : ((List.finRange m).filter (fun j => missRows s j == 1)).length = 2 * Ncirc s := by
          have hfeq := hb.2.2.1
          rw [ha0_zero, Nat.zero_mul, Nat.zero_add] at hfeq
          have hmul : ((List.finRange m).filter (fun j => missRows s j == 1)).length * r ^ (r - rectSpecCard s) =
              (2 * Ncirc s) * r ^ (r - rectSpecCard s) := hfeq.symm.trans hts.symm
          exact Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hrpos) hmul
        -- Since `B1_left ++ B1_right` has length `2 * Ncirc s` and is a Nodup subset of `B1`, every `j ∈ B1` lies in `B1_left ++ B1_right`!
        refine ⟨hno0, ?_⟩
        intro j hmj1
        let A := (List.finRange m).filter (specInCol s)
        let B1 := (List.finRange m).filter (fun j => missRows s j == 1)
        let B1_left := A.filter (fun j => !specInCol s (cycAdd hm j (m - 1)))
        let B1_right := (A.filter (fun j => !specInCol s (cycAdd hm j 1))).map (fun j => cycAdd hm j 1)
        have hstep_back : ∀ x : Fin m, cycAdd hm (cycAdd hm x 1) (m - 1) = x := fun x => by
          have h1m : 1 + (m - 1) = m := by omega
          rw [cycAdd_add, h1m, cycAdd_mod_self]
        -- Since `a0 = 0`, `B1_left = A` and `B1_right = A.map (+1)`!
        have hno_prev : ∀ x ∈ A, specInCol s (cycAdd hm x (m - 1)) = false := by
          intro x hx
          have hxsp := (List.mem_filter.mp hx).2
          cases hp : specInCol s (cycAdd hm x (m - 1))
          · rfl
          · exfalso; exact hno0 x ((missRows_eq_zero_iff (by omega) hlo s x).mpr ⟨hxsp, hp⟩)
        have hno_next : ∀ x ∈ A, specInCol s (cycAdd hm x 1) = false := by
          intro x hx
          have hxsp := (List.mem_filter.mp hx).2
          cases hn : specInCol s (cycAdd hm x 1)
          · rfl
          · exfalso
            have h0 := (missRows_eq_zero_iff (by omega) hlo s (cycAdd hm x 1)).mpr ⟨hn, by rw [hstep_back]; exact hxsp⟩
            exact hno0 (cycAdd hm x 1) h0
        have hB1l_eq : B1_left = A := by
          dsimp only [B1_left]
          rw [list_filter_eq_of_pointwise A _ (fun _ => true) (fun x hx => by simp [hno_prev x hx])]; simp
        have hB1r_eq : B1_right = A.map (fun x => cycAdd hm x 1) := by
          dsimp only [B1_right]; congr 1
          rw [list_filter_eq_of_pointwise A _ (fun _ => true) (fun x hx => by simp [hno_next x hx])]; simp
        have hnd_app : (B1_left ++ B1_right).Nodup := by
          rw [hB1l_eq, hB1r_eq]
          refine List.nodup_append.mpr ⟨(List.nodup_finRange m).filter _,
            nodup_map_of_inj ((List.nodup_finRange m).filter _) (fun a _ b _ h => cycAdd_inj_left hm h), ?_⟩
          intro x hx y hy hxy; subst hxy
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
          have h1 := (List.mem_filter.mp hx).2
          have h2 := hno_next z hz
          rw [h1] at h2; cases h2
        have hsub_B1 : ∀ x ∈ B1_left ++ B1_right, x ∈ B1 := by
          intro x hx
          rw [hB1l_eq, hB1r_eq] at hx
          cases List.mem_append.mp hx with
          | inl hxA =>
            have hxsp := (List.mem_filter.mp hxA).2
            exact List.mem_filter.mpr ⟨List.mem_finRange x, by simp [missRows_eq_one_of_left (by omega) hlo s x hxsp (hno_prev x hxA)]⟩
          | inr hxR =>
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hxR
            have hzsp := (List.mem_filter.mp hz).2
            exact List.mem_filter.mpr ⟨List.mem_finRange _, by simp [missRows_eq_one_of_right (by omega) hlo s z hzsp (hno_next z hz)]⟩
        have hlen_app : (B1_left ++ B1_right).length = 2 * Ncirc s := by
          rw [List.length_append, hB1l_eq, hB1r_eq, List.length_map]
          show A.length + A.length = 2 * A.length; omega
        have hj_in_B1 : j ∈ B1 := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hmj1]⟩
        have hj_in_app : j ∈ B1_left ++ B1_right :=
          Classical.byContradiction fun hnj => by
            have hle := nodup_length_le_of_subset (j :: (B1_left ++ B1_right)) B1
              (List.nodup_cons.mpr ⟨hnj, hnd_app⟩)
              (fun x hx => by cases List.mem_cons.mp hx with | inl h => exact h ▸ hj_in_B1 | inr h => exact hsub_B1 x h)
            simp only [List.length_cons, hlen_app] at hle
            have hB1len : B1.length = 2 * Ncirc s := ha1_eq
            omega
        rw [hB1l_eq, hB1r_eq] at hj_in_app
        cases List.mem_append.mp hj_in_app with
        | inl hjA => exact Or.inl (List.mem_filter.mp hjA).2
        | inr hjR =>
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hjR
          rw [hstep_back]
          exact Or.inr (List.mem_filter.mp hz).2
      -- Pick any circuit `s₀ ∈ cs` and any column `j₀` with `specInCol s₀ j₀ = true`!
      have hcs_ne : cs ≠ [] := fun h => by
        have : (cs.map W).sum = 0 := by rw [h]; rfl
        have hpos_r : 0 < r ^ r := Nat.pow_pos hrpos
        omega
      cases hcs_eq : cs with
      | nil => exact absurd hcs_eq hcs_ne
      | cons s₀ _ =>
        have hs₀ : s₀ ∈ cs := by rw [hcs_eq]; exact List.mem_cons_self ..
        have ⟨hc0, hN0_pos⟩ := (mem_rectCircuits_iff M s₀).mp hs₀
        have ⟨hk0_2, hk0_r⟩ := rectCircuits_card_bounds (by omega) (by omega) M hll hs₀
        have hA0_ne : (List.finRange m).filter (specInCol s₀) ≠ [] := fun h => by
          have : Ncirc s₀ = 0 := by show ((List.finRange m).filter (specInCol s₀)).length = 0; rw [h]; rfl
          omega
        cases hA0_eq : (List.finRange m).filter (specInCol s₀) with
        | nil => exact absurd hA0_eq hA0_ne
        | cons j₀ _ =>
          have hj₀_mem : j₀ ∈ (List.finRange m).filter (specInCol s₀) := by rw [hA0_eq]; exact List.mem_cons_self ..
          have hin0 : specInCol s₀ j₀ = true := (List.mem_filter.mp hj₀_mem).2
          let j_opp : Fin m := cycAdd hm j₀ r
          let j_prev : Fin m := cycAdd hm j_opp (m - 1)
          let i_star : Fin m := cycAdd hm j₀ (r - 1)
          have hj_opp_ne : j₀ ≠ j_opp := fun h => by
            have := cycSub_cycAdd hm j₀ r (by omega)
            dsimp only [j_opp] at h
            rw [← h] at this; simp [cycSub] at this; omega
          have hj_prev_eq : j_prev = cycAdd hm j₀ (r - 1) := by
            dsimp only [j_prev, j_opp]; rw [cycAdd_add]
            apply Fin.ext
            show (j₀.val + (r + (m - 1))) % m = (j₀.val + (r - 1)) % m
            have : j₀.val + (r + (m - 1)) = (j₀.val + (r - 1)) + m := by omega
            rw [this, Nat.add_mod_right]
          have hj_prev_ne : j₀ ≠ j_prev := fun h => by
            have := cycSub_cycAdd hm j₀ (r - 1) (by omega)
            rw [← hj_prev_eq, ← h] at this; simp [cycSub] at this; omega
          -- Key geometric facts at `m = 2 * r`:
          -- 1) `I_{j₀}` and `I_{j_opp}` are DISJOINT!
          have hI_disj : ∀ i : Fin m, cycSub i j₀ < r → ¬ (cycSub i j_opp < r) := by
            intro i hi
            have hst := cycSub_cycAdd_step hm i j₀ r (by omega)
            have hsub : m - r = r := by omega
            rw [hsub, Nat.mod_eq_of_lt (by omega)] at hst
            dsimp only [j_opp]; omega
          -- 2) `I_{j₀} ∩ I_{j_prev} = {i_star}`!
          have hI_inter : ∀ i : Fin m, cycSub i j₀ < r → cycSub i j_prev < r → i = i_star := by
            intro i hi1 hi2
            rw [hj_prev_eq] at hi2
            have hst := cycSub_cycAdd_step hm i j₀ (r - 1) (by omega)
            have hsub : m - (r - 1) = r + 1 := by omega
            rw [hsub] at hst
            have hd_eq : cycSub i j₀ = r - 1 := by
              by_cases hlt' : cycSub i j₀ < r - 1
              · rw [Nat.mod_eq_of_lt (by omega)] at hst; omega
              · omega
            exact ((cycAdd_eq_iff hm j₀ i (r - 1) (by omega)).mpr hd_eq).symm
          -- Helper: any circuit `s₁ ∈ cs` covering `(j_opp, t)` fits in `j_opp` or `j_prev`!
          have hcov_col : ∀ (t : Fin (r - 1) → Fin r) (s₁ : RectSpec m r),
              s₁ ∈ cs → inFcyc s₁ (j_opp, t) = true →
              missRows s₁ j_opp = 1 ∧ (specInCol s₁ j_opp = true ∨ specInCol s₁ j_prev = true) := by
            intro t s₁ hs₁ hinf
            have hmis : specMissing s₁ j_opp t ≤ 1 := of_decide_eq_true hinf
            have hadd := specMissing_eq_add (by omega) (by omega) s₁ j_opp t
            have hst := htight_struct s₁ hs₁
            have hm1 : missRows s₁ j_opp = 1 := by
              have hne0 := hst.1 j_opp; omega
            exact ⟨hm1, hst.2 j_opp hm1⟩
          -- Now find a circuit `s₁ ∈ cs` disjoint from `s₀` and a column `j₁ ∈ {j_opp, j_prev}` with `specInCol s₁ j₁ = true`!
          have hex_disj : ∃ s₁ ∈ cs, ∃ j₁ : Fin m, j₀ ≠ j₁ ∧ specInCol s₁ j₁ = true ∧
              (∀ i v, s₀ i = some v → s₁ i ≠ some v) := by
            -- Subcase A: `s₀ i_star = none` -> ANY `t` on `J_{j_opp}` works!
            cases hstar : s₀ i_star with
            | none =>
              let t0 : Fin (r - 1) → Fin r := fun _ => ⟨0, hrpos⟩
              obtain ⟨s₁, hs₁, hinf⟩ := hcover (j_opp, t0) (mem_Ucyc (j_opp, t0))
              have ⟨_, hcol1⟩ := hcov_col t0 s₁ hs₁ hinf
              have hdisj : ∀ i v, s₀ i = some v → s₁ i ≠ some v := by
                intro i v h0 h1
                have hi0 : cycSub i j₀ < r := (specInCol_iff s₀ j₀).mp hin0 i (by simp [h0])
                cases hcol1 with
                | inl hin_opp =>
                  have := (specInCol_iff s₁ j_opp).mp hin_opp i (by simp [h1])
                  exact hI_disj i hi0 this
                | inr hin_prev =>
                  have := (specInCol_iff s₁ j_prev).mp hin_prev i (by simp [h1])
                  have his : i = i_star := hI_inter i hi0 this
                  rw [his, hstar] at h0; cases h0
              cases hcol1 with
              | inl hin_opp => exact ⟨s₁, hs₁, j_opp, hj_opp_ne, hin_opp, hdisj⟩
              | inr hin_prev => exact ⟨s₁, hs₁, j_prev, hj_prev_ne, hin_prev, hdisj⟩
            | some v_star =>
              -- Subcase B: `s₀ i_star = some v_star`!
              -- Every `t ∈ allFuncs (r - 1) r` covered by some `s₁` with `s₁ i_star = some v_star` must have:
              --   `specInCol s₁ j_prev = true`, `missRows s₁ j_opp = 1`, `s₁` fixes last coordinate `r - 2` of `J_{j_opp}`,
              --   and matches `t` on ALL coordinates `0..r-2` of `J_{j_opp}`!
              -- Projecting onto `Fin (r - 2) → Fin r` (size `r ^ (r - 2) < r ^ (r - 1)`), at most `r ^ (r - 2)` tuples `t` can be covered!
              let cs_hit := cs.filter (fun s₁ => decide (s₁ i_star = some v_star ∧ specInCol s₁ j_prev = true))
              let last_u : Fin (r - 1) := ⟨r - 2, by omega⟩
              let last_row : Fin m := cycAdd hm j_opp (r - 2)
              have hlast_in_prev : cycSub last_row j_prev = r - 1 := by
                have hst := cycSub_cycAdd_step hm last_row j_opp (m - 1) (by omega)
                have h1 : m - (m - 1) = 1 := by omega
                have h2 : cycSub last_row j_opp = r - 2 := cycSub_cycAdd hm j_opp (r - 2) (by omega)
                rw [h1, h2, Nat.mod_eq_of_lt (by omega)] at hst
                dsimp only [j_prev]; omega
              -- Every `s₁ ∈ cs_hit` MUST have `(s₁ last_row).isSome = true` (since `missRows s₁ j_prev ≠ 0` and `specInCol s₁ j_prev = true`!)
              have hhit_last : ∀ s₁ ∈ cs_hit, (s₁ last_row).isSome = true := by
                intro s₁ hs₁
                have ⟨hs₁_cs, hp⟩ := List.mem_filter.mp hs₁
                have ⟨_, hin_prev⟩ := of_decide_eq_true hp
                have hne0 := (htight_struct s₁ hs₁_cs).1 j_prev
                have hpos_m : 0 < missRows s₁ j_prev := by omega
                have hnonempty : (List.finRange m).filter (fun i => (s₁ i).isSome && !inInt m (r - 1) j_prev i) ≠ [] :=
                  fun h => by
                    have h0 : missRows s₁ j_prev = 0 := by show ((List.finRange m).filter _).length = 0; rw [h]; rfl
                    omega
                cases hfl : (List.finRange m).filter (fun i => (s₁ i).isSome && !inInt m (r - 1) j_prev i) with
                | nil => exact absurd hfl hnonempty
                | cons i _ =>
                  have himem : i ∈ (List.finRange m).filter (fun i => (s₁ i).isSome && !inInt m (r - 1) j_prev i) := by
                    rw [hfl]; exact List.mem_cons_self ..
                  have ⟨hsi, hnot⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp himem).2
                  have hd_lt : cycSub i j_prev < r := (specInCol_iff s₁ j_prev).mp hin_prev i hsi
                  have hd_ge : ¬ (cycSub i j_prev < r - 1) := fun h => by
                    have := (inInt_iff j_prev i).mpr h; rw [this] at hnot; cases hnot
                  have hd_eq : cycSub i j_prev = r - 1 := by omega
                  have hi_eq : i = last_row := by
                    have h1 := cycAdd_cycSub hm i j_prev
                    have h2 := cycAdd_cycSub hm last_row j_prev
                    rw [← h1, ← h2, hd_eq, hlast_in_prev]
                  rwa [← hi_eq]
              -- Map `t : Fin (r - 1) → Fin r` covered by `cs_hit` injectively into `allFuncs (r - 2) r`!
              let bad_t := (allFuncs (r - 1) r).filter (fun t => cs_hit.any (fun s₁ => inFcyc s₁ (j_opp, t)))
              let proj : (Fin (r - 1) → Fin r) → (Fin (r - 2) → Fin r) := fun t u => t ⟨u.val, by omega⟩
              have hproj_inj : ∀ t₁ ∈ bad_t, ∀ t₂ ∈ bad_t, proj t₁ = proj t₂ → t₁ = t₂ := by
                intro t₁ ht₁ t₂ ht₂ hpeq
                obtain ⟨s₁, hs₁_hit, hinf1⟩ := List.any_eq_true.mp (List.mem_filter.mp ht₁).2
                obtain ⟨s₂, hs₂_hit, hinf2⟩ := List.any_eq_true.mp (List.mem_filter.mp ht₂).2
                have ⟨hs₁_cs, hp1⟩ := List.mem_filter.mp hs₁_hit
                have ⟨hs₂_cs, hp2⟩ := List.mem_filter.mp hs₂_hit
                have ⟨hs₁_star, hin1_prev⟩ := of_decide_eq_true hp1
                have ⟨hs₂_star, hin2_prev⟩ := of_decide_eq_true hp2
                have hm1 := (hcov_col t₁ s₁ hs₁_cs hinf1).1
                have hm2 := (hcov_col t₂ s₂ hs₂_cs hinf2).1
                -- Both `t₁` and `t₂` match `s₁` and `s₂` EXACTLY on ALL of `J_{j_opp}`!
                have hmatch1 : ∀ u : Fin (r - 1), match specOnInt hm s₁ j_opp u with | none => true | some v => t₁ u == v := by
                  have hmis := of_decide_eq_true hinf1
                  rw [specMissing_eq_add (by omega) (by omega) s₁ j_opp t₁, hm1] at hmis
                  have hnil : (List.finRange (r - 1)).filter (fun u =>
                      match specOnInt hm s₁ j_opp u with | none => false | some v => !(t₁ u == v)) = [] :=
                    List.eq_nil_of_length_eq_zero (by omega)
                  intro u
                  cases hsu : specOnInt hm s₁ j_opp u with
                  | none => rfl
                  | some v =>
                    cases htv : (t₁ u == v)
                    · exfalso
                      have := List.filter_eq_nil_iff.mp hnil u (List.mem_finRange u)
                      exact this (by simp [hsu, htv])
                    · exact htv
                have hmatch2 : ∀ u : Fin (r - 1), match specOnInt hm s₂ j_opp u with | none => true | some v => t₂ u == v := by
                  have hmis := of_decide_eq_true hinf2
                  rw [specMissing_eq_add (by omega) (by omega) s₂ j_opp t₂, hm2] at hmis
                  have hnil : (List.finRange (r - 1)).filter (fun u =>
                      match specOnInt hm s₂ j_opp u with | none => false | some v => !(t₂ u == v)) = [] :=
                    List.eq_nil_of_length_eq_zero (by omega)
                  intro u
                  cases hsu : specOnInt hm s₂ j_opp u with
                  | none => rfl
                  | some v =>
                    cases htv : (t₂ u == v)
                    · exfalso
                      have := List.filter_eq_nil_iff.mp hnil u (List.mem_finRange u)
                      exact this (by simp [hsu, htv])
                    · exact htv
                -- Prove `s₁ = s₂` by showing `subCard (sUnion s₁ s₂) ≤ r + 1`!
                have hs12 : s₁ = s₂ :=
                  Classical.byContradiction fun hne => by
                    have hrlt : r < m * r := by have : 2 * r ≤ m * r := Nat.mul_le_mul_right r (by omega); omega
                    have hge := M.copaving_circuit_union_ge hrlt hcop
                      ((mem_rectCircuits_iff M s₁).mp hs₁_cs).1
                      ((mem_rectCircuits_iff M s₂).mp hs₂_cs).1
                      (fun h => hne (rectSpecToSub_inj h))
                    let cov : Subset (m * r) :=
                      sInsert (sInsert (cycTupleSub j_opp t₁) (rectIdx i_star v_star)) (rectIdx last_row (t₂ last_u))
                    have hcov_card : subCard cov ≤ r + 1 := by
                      have hbase := subCard_cycTupleSub (by omega) (by omega) j_opp t₁
                      have h1 : ∀ (S : Subset (m * r)) (x : Fin (m * r)), subCard (sInsert S x) ≤ subCard S + 1 := fun S x => by
                        cases hx : S x
                        · rw [subCard_insert_of_false S x hx]; omega
                        · have : sInsert S x = S := by
                            funext e; by_cases he : e = x
                            · subst he; rw [sInsert_self, hx]
                            · rw [sInsert_ne _ he]
                          rw [this]; omega
                      have ha := h1 (cycTupleSub j_opp t₁) (rectIdx i_star v_star)
                      have hb := h1 (sInsert (cycTupleSub j_opp t₁) (rectIdx i_star v_star)) (rectIdx last_row (t₂ last_u))
                      dsimp only [cov]; omega
                    have hsub_cov : isSub (sUnion (rectSpecToSub s₁) (rectSpecToSub s₂)) cov := by
                      intro e he
                      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
                      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hrpos⟩
                      have heq : e = rectIdx i c := rectIdx_decomp hrpos e
                      rw [heq] at he ⊢
                      dsimp only [cov]
                      simp only [sUnion, rectSpecToSub_rectIdx, Bool.or_eq_true] at he
                      have hrow_pos : ∀ i : Fin m, cycSub i j_prev < r → i = i_star ∨ cycSub i j_opp < r - 1 := by
                        intro i hip
                        have hst := cycSub_cycAdd_step hm i j_opp (m - 1) (by omega)
                        have h1 : m - (m - 1) = 1 := by omega
                        rw [h1] at hst
                        change cycSub i j_prev = (cycSub i j_opp + 1) % m at hst
                        by_cases hlast : cycSub i j_opp = m - 1
                        · left
                          have hcs : cycSub i_star j_opp = m - 1 := by
                            have := cycSub_cycAdd_step hm i_star j₀ r (by omega)
                            have h1' : cycSub i_star j₀ = r - 1 := cycSub_cycAdd hm j₀ (r - 1) (by omega)
                            rw [h1'] at this
                            have h2' : r - 1 + (m - r) = m - 1 := by omega
                            rw [h2', Nat.mod_eq_of_lt (by omega)] at this; exact this
                          have h1' := cycAdd_cycSub hm i j_opp
                          have h2' := cycAdd_cycSub hm i_star j_opp
                          rw [← h1', ← h2', hlast, hcs]
                        · right
                          have hltm : cycSub i j_opp + 1 < m := by have := cycSub_lt hm i j_opp; omega
                          rw [Nat.mod_eq_of_lt hltm] at hst; omega
                      cases he with
                      | inl h1 =>
                        cases hsi : s₁ i with
                        | none => simp [hsi] at h1
                        | some v =>
                          simp only [hsi] at h1
                          have hvc : v = c := (beq_fin_eq v c).mp h1
                          subst hvc
                          have hip : cycSub i j_prev < r := (specInCol_iff s₁ j_prev).mp hin1_prev i (by simp [hsi])
                          cases hrow_pos i hip with
                          | inl his =>
                            rw [his] at hsi ⊢; rw [hs₁_star] at hsi
                            have hv : v_star = c := Option.some.inj hsi
                            rw [← hv]
                            by_cases hlast_e : rectIdx i_star v_star = rectIdx last_row (t₂ last_u)
                            · rw [hlast_e, sInsert_self]
                            · rw [sInsert_ne _ hlast_e, sInsert_self]
                          | inr hd =>
                            let u : Fin (r - 1) := ⟨cycSub i j_opp, hd⟩
                            have hi_eq : cycAdd hm j_opp u.val = i := cycAdd_cycSub hm i j_opp
                            have hm_u := hmatch1 u
                            simp only [specOnInt, hi_eq, hsi] at hm_u
                            have htu : t₁ u = c := (beq_fin_eq ..).mp hm_u
                            have hin_ct : cycTupleSub j_opp t₁ (rectIdx i c) = true := by
                              rw [cycTupleSub_rectIdx]; simp only [hd, dite_true]; exact (beq_fin_eq ..).mpr htu
                            by_cases h1e : rectIdx i c = rectIdx last_row (t₂ last_u)
                            · rw [h1e, sInsert_self]
                            · rw [sInsert_ne _ h1e]
                              by_cases h2e : rectIdx i c = rectIdx i_star v_star
                              · rw [h2e, sInsert_self]
                              · rw [sInsert_ne _ h2e]; exact hin_ct
                      | inr h2 =>
                        cases hsi : s₂ i with
                        | none => simp [hsi] at h2
                        | some v =>
                          simp only [hsi] at h2
                          have hvc : v = c := (beq_fin_eq v c).mp h2
                          subst hvc
                          have hip : cycSub i j_prev < r := (specInCol_iff s₂ j_prev).mp hin2_prev i (by simp [hsi])
                          cases hrow_pos i hip with
                          | inl his =>
                            rw [his] at hsi ⊢; rw [hs₂_star] at hsi
                            have hv : v_star = c := Option.some.inj hsi
                            rw [← hv]
                            by_cases hlast_e : rectIdx i_star v_star = rectIdx last_row (t₂ last_u)
                            · rw [hlast_e, sInsert_self]
                            · rw [sInsert_ne _ hlast_e, sInsert_self]
                          | inr hd =>
                            let u : Fin (r - 1) := ⟨cycSub i j_opp, hd⟩
                            have hi_eq : cycAdd hm j_opp u.val = i := cycAdd_cycSub hm i j_opp
                            have hm_u := hmatch2 u
                            simp only [specOnInt, hi_eq, hsi] at hm_u
                            have htu : t₂ u = c := (beq_fin_eq ..).mp hm_u
                            by_cases hul : u.val < r - 2
                            · have hpeq_u : t₁ u = t₂ u := congrFun hpeq ⟨u.val, hul⟩
                              have hin_ct : cycTupleSub j_opp t₁ (rectIdx i c) = true := by
                                rw [cycTupleSub_rectIdx]; simp only [hd, dite_true]
                                exact (beq_fin_eq ..).mpr (hpeq_u.trans htu)
                              by_cases h1e : rectIdx i c = rectIdx last_row (t₂ last_u)
                              · rw [h1e, sInsert_self]
                              · rw [sInsert_ne _ h1e]
                                by_cases h2e : rectIdx i c = rectIdx i_star v_star
                                · rw [h2e, sInsert_self]
                                · rw [sInsert_ne _ h2e]; exact hin_ct
                            · have hu_eq : u = last_u := Fin.ext (by show u.val = r - 2; omega)
                              have hi_last : i = last_row := by rw [← hi_eq, hu_eq]
                              rw [hi_last, ← htu, hu_eq, sInsert_self]
                    have hle_cov := subCard_mono hsub_cov
                    omega
                -- Now `s₁ = s₂`! Since `(s₁ last_row).isSome = true`, `t₁ last_u = t₂ last_u` as well!
                subst hs12
                funext u
                by_cases hul : u.val < r - 2
                · exact congrFun hpeq ⟨u.val, hul⟩
                · have hu_eq : u = last_u := Fin.ext (by show u.val = r - 2; omega)
                  subst hu_eq
                  have hsl := hhit_last s₁ hs₁_hit
                  cases hlv : s₁ last_row with
                  | none => simp [hlv] at hsl
                  | some w =>
                    have h1 := hmatch1 last_u
                    have h2 := hmatch2 last_u
                    have hlast_eq : specOnInt hm s₁ j_opp last_u = some w := hlv
                    rw [hlast_eq] at h1 h2
                    exact ((beq_fin_eq ..).mp h1).trans ((beq_fin_eq ..).mp h2).symm
              -- Therefore `bad_t.length ≤ (allFuncs (r - 2) r).length = r ^ (r - 2) < r ^ (r - 1)`!
              have hbad_lt : bad_t.length < (allFuncs (r - 1) r).length := by
                have hnd_bad : bad_t.Nodup := (allMaps_nodup (List.finRange r) (List.nodup_finRange r) (r - 1)).filter _
                have hnd_img : (bad_t.map proj).Nodup := nodup_map_of_inj hnd_bad hproj_inj
                have hsub_proj : ∀ y ∈ bad_t.map proj, y ∈ allFuncs (r - 2) r := fun y _ =>
                  allMaps_complete (List.finRange r) List.mem_finRange (r - 2) y
                have hle_proj := nodup_length_le_of_subset (bad_t.map proj) (allFuncs (r - 2) r) hnd_img hsub_proj
                rw [List.length_map] at hle_proj
                have hlen1 : (allFuncs (r - 2) r).length = r ^ (r - 2) := by simp [allFuncs, allMaps_length]
                have hlen2 : (allFuncs (r - 1) r).length = r ^ (r - 1) := by simp [allFuncs, allMaps_length]
                have hpow_lt : r ^ (r - 2) < r ^ (r - 1) := by
                  have h1 : r - 1 = (r - 2) + 1 := by omega
                  rw [h1, Nat.pow_succ]
                  have hpos2 : 0 < r ^ (r - 2) := Nat.pow_pos hrpos
                  have : r ^ (r - 2) * 1 < r ^ (r - 2) * r := Nat.mul_lt_mul_of_pos_left (by omega) hpos2
                  simpa using this
                omega
              -- So there exists `t₁ ∈ allFuncs (r - 1) r` with `t₁ ∉ bad_t`!
              have hex_good_t : ∃ t₁ ∈ allFuncs (r - 1) r, t₁ ∉ bad_t :=
                Classical.byContradiction fun hnone => by
                  have hsub_all : ∀ t ∈ allFuncs (r - 1) r, t ∈ bad_t := fun t ht =>
                    Classical.byContradiction fun hnt => hnone ⟨t, ht, hnt⟩
                  have hle := nodup_length_le_of_subset (allFuncs (r - 1) r) bad_t
                    (allMaps_nodup (List.finRange r) (List.nodup_finRange r) (r - 1)) hsub_all
                  omega
              obtain ⟨t₁, _, ht₁_not⟩ := hex_good_t
              obtain ⟨s₁, hs₁, hinf1⟩ := hcover (j_opp, t₁) (mem_Ucyc (j_opp, t₁))
              have ⟨_, hcol1⟩ := hcov_col t₁ s₁ hs₁ hinf1
              have hnot_hit : ¬ (s₁ i_star = some v_star ∧ specInCol s₁ j_prev = true) := by
                intro hhit
                apply ht₁_not
                refine List.mem_filter.mpr ⟨allMaps_complete (List.finRange r) List.mem_finRange (r - 1) t₁, ?_⟩
                exact List.any_eq_true.mpr ⟨s₁, List.mem_filter.mpr ⟨hs₁, decide_eq_true hhit⟩, hinf1⟩
              have hdisj : ∀ i v, s₀ i = some v → s₁ i ≠ some v := by
                intro i v h0 h1
                have hi0 : cycSub i j₀ < r := (specInCol_iff s₀ j₀).mp hin0 i (by simp [h0])
                cases hcol1 with
                | inl hin_opp =>
                  exact hI_disj i hi0 ((specInCol_iff s₁ j_opp).mp hin_opp i (by simp [h1]))
                | inr hin_prev =>
                  have his : i = i_star := hI_inter i hi0 ((specInCol_iff s₁ j_prev).mp hin_prev i (by simp [h1]))
                  subst his
                  rw [hstar] at h0; have hv := Option.some.inj h0.symm; subst hv
                  exact hnot_hit ⟨h1, hin_prev⟩
              cases hcol1 with
              | inl hin_opp => exact ⟨s₁, hs₁, j_opp, hj_opp_ne, hin_opp, hdisj⟩
              | inr hin_prev => exact ⟨s₁, hs₁, j_prev, hj_prev_ne, hin_prev, hdisj⟩
          obtain ⟨s₁, hs₁, j₁, hj01, hin1, hdisj⟩ := hex_disj
          have hc1 : M.isCircuit (rectSpecToSub s₁) := ((mem_rectCircuits_iff M s₁).mp hs₁).1
          obtain ⟨p₀, hp₀_mem, hge2⟩ :=
            exists_p0_ge_two_of_disjoint_circuits (by omega) (by omega) M hc0 hc1 hj01 hin0 hin1 hdisj
          have hsum_bad_le : ((rectArrs m r).map (circBadColCount M)).sum ≤ (rectArrs m r).length := by
            have hle := sum_circBadColCount_le hrpos (by omega) M
            have hlen := rectArrs_length (m := m) hrpos
            have hpow : r ^ r * (r ^ (m - r) * (permSlotCount r hrpos) ^ m) = r ^ m * (permSlotCount r hrpos) ^ m := by
              have hadd : r + (m - r) = m := by omega
              rw [← Nat.mul_assoc, ← Nat.pow_add, hadd]
            have hmul := Nat.mul_le_mul_right (r ^ (m - r) * (permSlotCount r hrpos) ^ m) hsumW_le
            rw [hpow, ← hlen] at hmul
            exact Nat.le_trans hle hmul
          obtain ⟨p, hp, hz⟩ :=
            exists_zero_of_sum_le_of_ge_two (rectArrs m r) (circBadColCount M) hsum_bad_le p₀ hp₀_mem hge2
          exact finish p hp hz

-- Row-relabeling of a matroid `M : Matroid (m * r) r` along a bijection `ρ : Fin m → Fin m`!
def relabelSub {m r : Nat} (ρ : Fin m → Fin m) (S : Subset (m * r)) : Subset (m * r) :=
  fun e =>
    if hr : r > 0 then
      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      S (rectIdx (ρ i) c)
    else false

theorem relabelSub_rectIdx {m r : Nat} (ρ : Fin m → Fin m) (S : Subset (m * r))
    (i : Fin m) (c : Fin r) :
    relabelSub ρ S (rectIdx i c) = S (rectIdx (ρ i) c) := by
  have hr : r > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r + c.val) / r = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r + c.val) % r = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [relabelSub, rectIdx, hr, dite_true]
  have hi : (⟨(i.val * r + c.val) / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ (rectIdx i c).isLt)⟩ : Fin m) = i :=
    Fin.ext hdiv
  simp only [hi, hmod]

theorem relabelSub_comp {m r : Nat} (hr : r > 0) (ρ₁ ρ₂ : Fin m → Fin m) (S : Subset (m * r)) :
    relabelSub ρ₁ (relabelSub ρ₂ S) = relabelSub (fun i => ρ₂ (ρ₁ i)) S := by
  funext e
  let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
  let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
  have he : e = rectIdx i c := rectIdx_decomp hr e
  rw [he, relabelSub_rectIdx, relabelSub_rectIdx, relabelSub_rectIdx]

theorem relabelSub_id {m r : Nat} (hr : r > 0) (S : Subset (m * r)) :
    relabelSub id S = S := by
  funext e
  let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
  let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
  have he : e = rectIdx i c := rectIdx_decomp hr e
  rw [he, relabelSub_rectIdx]; rfl

theorem subCard_relabelSub {m r : Nat} (hr : r > 0) {ρ : Fin m → Fin m} (hbij : IsBijective ρ)
    (S : Subset (m * r)) :
    subCard (relabelSub ρ S) = subCard S := by
  let f : Fin (m * r) → Fin (m * r) := fun e =>
    rectIdx (ρ ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩)
            ⟨e.val % r, Nat.mod_lt e.val hr⟩
  have hf_rect : ∀ i c, f (rectIdx i c) = rectIdx (ρ i) c := fun i c => by
    have hdiv : (i.val * r + c.val) / r = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
    have hmod : (i.val * r + c.val) % r = c.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
    dsimp only [f]
    have hi : (⟨((rectIdx i c).val) / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ (rectIdx i c).isLt)⟩ : Fin m) = i :=
      Fin.ext hdiv
    have hc : (⟨((rectIdx i c).val) % r, Nat.mod_lt _ hr⟩ : Fin r) = c :=
      Fin.ext hmod
    rw [hi, hc]
  have hf_inj : ∀ a b, f a = f b → a = b := fun a b hab => by
    have ha := rectIdx_decomp hr a
    have hb := rectIdx_decomp hr b
    rw [ha, hb, hf_rect, hf_rect] at hab
    have ⟨hrow, hcol⟩ := rectIdx_inj hab
    rw [ha, hb, hbij.1 _ _ hrow, hcol]
  let l1 := (List.finRange (m * r)).filter (relabelSub ρ S)
  let l2 := (List.finRange (m * r)).filter S
  have hnd1 : (l1.map f).Nodup := nodup_map_of_inj ((List.nodup_finRange _).filter _) (fun a _ b _ h => hf_inj a b h)
  have hnd2 : l2.Nodup := (List.nodup_finRange _).filter _
  have hsub1 : ∀ x ∈ l1.map f, x ∈ l2 := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    have hsa := (List.mem_filter.mp ha).2
    let i : Fin m := ⟨a.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ a.isLt)⟩
    let c : Fin r := ⟨a.val % r, Nat.mod_lt a.val hr⟩
    have hae : a = rectIdx i c := rectIdx_decomp hr a
    rw [hae, relabelSub_rectIdx] at hsa
    rw [hae, hf_rect]
    exact List.mem_filter.mpr ⟨List.mem_finRange _, hsa⟩
  have hsub2 : ∀ x ∈ l2, x ∈ l1.map f := by
    intro x hx
    have hsx := (List.mem_filter.mp hx).2
    let i : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let c : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hxe : x = rectIdx i c := rectIdx_decomp hr x
    obtain ⟨i0, hi0⟩ := hbij.2 i
    refine List.mem_map.mpr ⟨rectIdx i0 c, List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩, ?_⟩
    · rw [relabelSub_rectIdx, hi0, ← hxe]; exact hsx
    · rw [hf_rect, hi0, ← hxe]
  have hle1 := nodup_length_le_of_subset (l1.map f) l2 hnd1 hsub1
  have hle2 := nodup_length_le_of_subset l2 (l1.map f) hnd2 hsub2
  rw [List.length_map] at hle1 hle2
  show l1.length = l2.length; omega

-- Pull back a matroid `M : Matroid (m * r) r` along a row bijection `ρ` (inverse `ρinv`)!
def Matroid.relabelRows {m r : Nat} (hr : r > 0) (M : Matroid (m * r) r)
    (ρ ρinv : Fin m → Fin m) (hL : ∀ i, ρinv (ρ i) = i) (hR : ∀ i, ρ (ρinv i) = i) :
    Matroid (m * r) r where
  isBasis B := M.isBasis (relabelSub ρinv B)
  card_eq B hB := by
    have hbij : IsBijective ρinv := ⟨fun a b h => by rw [← hR a, ← hR b, h], fun y => ⟨ρ y, hL y⟩⟩
    have h1 := M.card_eq _ hB
    rwa [subCard_relabelSub hr hbij] at h1
  nonempty := by
    obtain ⟨B, hB⟩ := M.nonempty
    refine ⟨relabelSub ρ B, ?_⟩
    rw [relabelSub_comp hr]
    have : (fun i => ρ (ρinv i)) = id := funext hR
    rwa [this, relabelSub_id hr]
  exchange B₁ B₂ h1 h2 x hx1 hx2 := by
    let ix : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let cx : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx ix cx := rectIdx_decomp hr x
    let x' := rectIdx (ρ ix) cx
    have hx1' : relabelSub ρinv B₁ x' = true := by
      dsimp only [x']; rw [relabelSub_rectIdx, hL, ← hx_eq]; exact hx1
    have hx2' : relabelSub ρinv B₂ x' = false := by
      dsimp only [x']; rw [relabelSub_rectIdx, hL, ← hx_eq]; exact hx2
    obtain ⟨y', hy2', hy1', hbas'⟩ := M.exchange _ _ h1 h2 x' hx1' hx2'
    let iy : Fin m := ⟨y'.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ y'.isLt)⟩
    let cy : Fin r := ⟨y'.val % r, Nat.mod_lt y'.val hr⟩
    have hy'_eq : y' = rectIdx iy cy := rectIdx_decomp hr y'
    let y := rectIdx (ρinv iy) cy
    have hy2 : B₂ y = true := by
      rw [hy'_eq, relabelSub_rectIdx] at hy2'; exact hy2'
    have hy1 : B₁ y = false := by
      rw [hy'_eq, relabelSub_rectIdx] at hy1'; exact hy1'
    refine ⟨y, hy2, hy1, ?_⟩
    have heq_sub : relabelSub ρinv (sInsert (sErase B₁ x) y) = sInsert (sErase (relabelSub ρinv B₁) x') y' := by
      funext e
      let ie : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let ce : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      have hee : e = rectIdx ie ce := rectIdx_decomp hr e
      rw [hee, relabelSub_rectIdx]
      have hy_iff : rectIdx (ρinv ie) ce = y ↔ rectIdx ie ce = y' := by
        dsimp only [y]; rw [hy'_eq]
        constructor
        · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
          have : ie = iy := by rw [← hR ie, ← hR iy, hr']
          rw [this, hc']
        · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h; rw [hr', hc']
      have hx_iff : rectIdx (ρinv ie) ce = x ↔ rectIdx ie ce = x' := by
        dsimp only [x']; rw [hx_eq]
        constructor
        · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
          have : ie = ρ ix := by rw [← hR ie, hr']
          rw [this, hc']
        · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h; rw [hr', hL, hc']
      by_cases hey : rectIdx ie ce = y'
      · rw [hy_iff.mpr hey, sInsert_self, hey, sInsert_self]
      · have hny : rectIdx (ρinv ie) ce ≠ y := fun h => hey (hy_iff.mp h)
        rw [sInsert_ne _ hny, sInsert_ne _ hey]
        by_cases hex : rectIdx ie ce = x'
        · rw [hx_iff.mpr hex, sErase_self, hex, sErase_self]
        · have hnx : rectIdx (ρinv ie) ce ≠ x := fun h => hex (hx_iff.mp h)
          rw [sErase_ne _ hnx, sErase_ne _ hex, relabelSub_rectIdx]
    rwa [heq_sub]

theorem Matroid.relabelRows_isCopaving {m r : Nat} (hr : r > 0) (M : Matroid (m * r) r)
    (hcop : M.isCopaving) (ρ ρinv : Fin m → Fin m)
    (hL : ∀ i, ρinv (ρ i) = i) (hR : ∀ i, ρ (ρinv i) = i) :
    (M.relabelRows hr ρ ρinv hL hR).isCopaving := by
  have hbij_inv : IsBijective ρinv := ⟨fun a b h => by rw [← hR a, ← hR b, h], fun y => ⟨ρ y, hL y⟩⟩
  have hbij : IsBijective ρ := ⟨fun a b h => by rw [← hL a, ← hL b, h], fun y => ⟨ρinv y, hR y⟩⟩
  intro S hScard
  have hScard' : subCard (relabelSub ρinv S) = m * r - r - 1 := by
    rwa [subCard_relabelSub hr hbij_inv]
  obtain ⟨B', hB', hsub'⟩ := hcop (relabelSub ρinv S) hScard'
  refine ⟨relabelSub ρ B', ?_, ?_⟩
  · change M.isBasis (relabelSub ρinv (sCompl (relabelSub ρ B')))
    have hcomm : relabelSub ρinv (sCompl (relabelSub ρ B')) = sCompl B' := by
      funext e
      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      have he : e = rectIdx i c := rectIdx_decomp hr e
      rw [he, relabelSub_rectIdx]; simp only [sCompl, relabelSub_rectIdx, hR]
    rw [hcomm]; exact hB'
  · intro e he
    let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
    let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
    have heq : e = rectIdx i c := rectIdx_decomp hr e
    rw [heq, relabelSub_rectIdx]
    have h1 : relabelSub ρinv S (rectIdx (ρ i) c) = true := by
      rw [relabelSub_rectIdx, hL, ← heq]; exact he
    exact hsub' (rectIdx (ρ i) c) h1

theorem Matroid.relabelRows_isLoopless {m r : Nat} (hr : r > 0) (M : Matroid (m * r) r)
    (hll : M.isLoopless) (ρ ρinv : Fin m → Fin m)
    (hL : ∀ i, ρinv (ρ i) = i) (hR : ∀ i, ρ (ρinv i) = i) :
    (M.relabelRows hr ρ ρinv hL hR).isLoopless := by
  intro e
  let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
  let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
  have heq : e = rectIdx i c := rectIdx_decomp hr e
  obtain ⟨B, hB, hBe⟩ := hll (rectIdx (ρ i) c)
  refine ⟨relabelSub ρ B, ?_, ?_⟩
  · change M.isBasis (relabelSub ρinv (relabelSub ρ B))
    rw [relabelSub_comp hr]
    have : (fun x => ρ (ρinv x)) = id := funext hR
    rwa [this, relabelSub_id hr]
  · rw [heq, relabelSub_rectIdx]; exact hBe

theorem Matroid.relabelRows_isCircuit_iff {m r : Nat} (hr : r > 0) (M : Matroid (m * r) r)
    (ρ ρinv : Fin m → Fin m) (hL : ∀ i, ρinv (ρ i) = i) (hR : ∀ i, ρ (ρinv i) = i)
    (C : Subset (m * r)) :
    (M.relabelRows hr ρ ρinv hL hR).isCircuit C ↔ M.isCircuit (relabelSub ρinv C) := by
  have hind_iff : ∀ S : Subset (m * r),
      (M.relabelRows hr ρ ρinv hL hR).isIndep S ↔ M.isIndep (relabelSub ρinv S) := fun S => by
    constructor
    · rintro ⟨B, hB, hsub⟩
      refine ⟨relabelSub ρinv B, hB, fun e he => ?_⟩
      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      have hee : e = rectIdx i c := rectIdx_decomp hr e
      rw [hee, relabelSub_rectIdx] at he ⊢; exact hsub _ he
    · rintro ⟨B', hB', hsub'⟩
      refine ⟨relabelSub ρ B', ?_, fun e he => ?_⟩
      · change M.isBasis (relabelSub ρinv (relabelSub ρ B'))
        rw [relabelSub_comp hr]; have : (fun x => ρ (ρinv x)) = id := funext hR; rwa [this, relabelSub_id hr]
      · let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
        let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
        have hee : e = rectIdx i c := rectIdx_decomp hr e
        rw [hee, relabelSub_rectIdx]
        exact hsub' (rectIdx (ρ i) c) (by rw [relabelSub_rectIdx, hL, ← hee]; exact he)
  have herase_rel : ∀ (x : Fin (m * r)),
      relabelSub ρinv (sErase C x) =
        sErase (relabelSub ρinv C) (rectIdx (ρ ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩)
          ⟨x.val % r, Nat.mod_lt x.val hr⟩) := fun x => by
    let ix : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let cx : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx ix cx := rectIdx_decomp hr x
    funext e
    let ie : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
    let ce : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
    have hee : e = rectIdx ie ce := rectIdx_decomp hr e
    rw [hee, relabelSub_rectIdx]
    have hx_iff : rectIdx (ρinv ie) ce = x ↔ rectIdx ie ce = rectIdx (ρ ix) cx := by
      rw [hx_eq]; constructor
      · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h; rw [← hR ie, hr', hc']
      · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h; rw [hr', hL, hc']
    by_cases hex : rectIdx ie ce = rectIdx (ρ ix) cx
    · rw [hx_iff.mpr hex, sErase_self, hex, sErase_self]
    · have hnx : rectIdx (ρinv ie) ce ≠ x := fun h => hex (hx_iff.mp h)
      rw [sErase_ne _ hnx, sErase_ne _ hex, relabelSub_rectIdx]
  constructor
  · rintro ⟨hdep, hmin⟩
    refine ⟨fun hi => hdep ((hind_iff C).mpr hi), fun y hy => ?_⟩
    let iy : Fin m := ⟨y.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ y.isLt)⟩
    let cy : Fin r := ⟨y.val % r, Nat.mod_lt y.val hr⟩
    have hy_eq : y = rectIdx iy cy := rectIdx_decomp hr y
    let x := rectIdx (ρinv iy) cy
    have hx : C x = true := by rw [hy_eq, relabelSub_rectIdx] at hy; exact hy
    have h1 := (hind_iff (sErase C x)).mp (hmin x hx)
    have h2 := herase_rel x
    have hdiv : ((ρinv iy).val * r + cy.val) / r = (ρinv iy).val := by
      rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt cy.isLt, Nat.add_zero]
    have hmod : ((ρinv iy).val * r + cy.val) % r = cy.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt cy.isLt]
    have hx' : rectIdx (ρ ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩)
        ⟨x.val % r, Nat.mod_lt x.val hr⟩ = y := by
      have hi' : (⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩ : Fin m) = ρinv iy := Fin.ext hdiv
      have hc' : (⟨x.val % r, Nat.mod_lt x.val hr⟩ : Fin r) = cy := Fin.ext hmod
      rw [hi', hc', hR, ← hy_eq]
    rwa [h2, hx'] at h1
  · rintro ⟨hdep, hmin⟩
    refine ⟨fun hi => hdep ((hind_iff C).mp hi), fun x hx => ?_⟩
    rw [hind_iff, herase_rel x]
    let ix : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let cx : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx ix cx := rectIdx_decomp hr x
    exact hmin (rectIdx (ρ ix) cx) (by rw [relabelSub_rectIdx, hL, ← hx_eq]; exact hx)

-- Helper: antipodal rows `{0, r}` have `Ncirc = 0` at `m = 2 * r`!
theorem Ncirc_zero_of_antipodal {r : Nat} (hr : r ≥ 2) (s : RectSpec (2 * r) r)
    (h0 : (s ⟨0, by omega⟩).isSome = true) (hr' : (s ⟨r, by omega⟩).isSome = true) :
    Ncirc s = 0 := by
  rw [Ncirc, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j _ hsp
  have h1 : cycSub ⟨0, by omega⟩ j < r := (specInCol_iff s j).mp hsp ⟨0, by omega⟩ h0
  have h2 : cycSub ⟨r, by omega⟩ j < r := (specInCol_iff s j).mp hsp ⟨r, by omega⟩ hr'
  simp only [cycSub] at h1 h2
  have hj := j.isLt
  by_cases hj0 : j.val = 0
  · rw [hj0] at h2
    have hmod : (r + 2 * r - 0) % (2 * r) = r := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : r < 2 * r)]
    rw [hmod] at h2; omega
  · by_cases hjr : j.val ≤ r
    · have ha : (0 + 2 * r - j.val) % (2 * r) = 2 * r - j.val := by
        have hlt : 0 + 2 * r - j.val < 2 * r := by omega
        rw [Nat.mod_eq_of_lt hlt]; omega
      rw [ha] at h1; omega
    · have hc : (r + 2 * r - j.val) % (2 * r) = r + 2 * r - j.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hc] at h2; omega

-- Helper: rows `{0, r - 1}` have `Ncirc ≤ 1` at `m = 2 * r`!
theorem Ncirc_le_one_of_dist_r_sub_one {r : Nat} (hr : r ≥ 2) (s : RectSpec (2 * r) r)
    (h0 : (s ⟨0, by omega⟩).isSome = true) (hr1 : (s ⟨r - 1, by omega⟩).isSome = true) :
    Ncirc s ≤ 1 := by
  let z : Fin (2 * r) := ⟨0, by omega⟩
  have hsub : ∀ j ∈ (List.finRange (2 * r)).filter (specInCol s), j ∈ [z] := by
    intro j hj
    have hsp := (List.mem_filter.mp hj).2
    have h1 : cycSub ⟨0, by omega⟩ j < r := (specInCol_iff s j).mp hsp ⟨0, by omega⟩ h0
    have h2 : cycSub ⟨r - 1, by omega⟩ j < r := (specInCol_iff s j).mp hsp ⟨r - 1, by omega⟩ hr1
    have hjlt := j.isLt
    simp only [cycSub] at h1 h2
    have hj0 : j.val = 0 := by
      by_cases h : j.val = 0
      · exact h
      · exfalso
        have ha : (0 + 2 * r - j.val) % (2 * r) = 2 * r - j.val := by
          have hlt : 0 + 2 * r - j.val < 2 * r := by omega
          rw [Nat.mod_eq_of_lt hlt]; omega
        rw [ha] at h1
        have hb : (r - 1 + 2 * r - j.val) % (2 * r) = r - 1 + 2 * r - j.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hb] at h2; omega
    have hjeq : j = z := Fin.ext hj0
    subst hjeq; exact List.mem_cons_self ..
  exact nodup_length_le_of_subset _ [z] ((List.nodup_finRange _).filter _) hsub

-- Helper: build a bijection `ρ` (with inverse `ρinv`) on `Fin m` sending two distinct points `a ≠ b` to two distinct targets `u ≠ v`!
theorem exists_bij_two {m : Nat} {a b u v : Fin m} (hab : a ≠ b) (huv : u ≠ v) :
    ∃ ρ ρinv : Fin m → Fin m,
      (∀ i, ρinv (ρ i) = i) ∧ (∀ i, ρ (ρinv i) = i) ∧ ρ a = u ∧ ρ b = v := by
  let f₁ := swapVal a u
  let f₂ := swapVal (f₁ b) v
  let ρ : Fin m → Fin m := fun i => f₂ (f₁ i)
  let ρinv : Fin m → Fin m := fun i => f₁ (f₂ i)
  have hf1a : f₁ a = u := by simp [f₁, swapVal]
  have hf1b_ne : f₁ b ≠ u := fun h => hab.symm (swapVal_inj a u (h.trans hf1a.symm))
  refine ⟨ρ, ρinv, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only [ρ, ρinv, f₁, f₂]; rw [swapVal_invol, swapVal_invol]
  · intro i; dsimp only [ρ, ρinv, f₁, f₂]; rw [swapVal_invol, swapVal_invol]
  · dsimp only [ρ, f₂]; rw [hf1a]
    simp [swapVal, beq_fin_false_of_ne hf1b_ne.symm, beq_fin_false_of_ne huv]
  · dsimp only [ρ, f₂]; simp [swapVal]

-- Helper: extract the two distinct rows of any size-2 `RectSpec m r`!
theorem exists_two_rows_of_card_two {m r : Nat} {s : RectSpec m r} (hk : rectSpecCard s = 2) :
    ∃ a b : Fin m, a ≠ b ∧ (s a).isSome = true ∧ (s b).isSome = true := by
  let l := (List.finRange m).filter (fun i => (s i).isSome)
  have hlen : l.length = 2 := hk
  cases hl : l with
  | nil => rw [hl] at hlen; simp at hlen
  | cons a rest =>
    cases hr' : rest with
    | nil => rw [hl, hr'] at hlen; simp at hlen
    | cons b tail =>
      have hnd : (a :: b :: tail).Nodup := by rw [← hr', ← hl]; exact (List.nodup_finRange m).filter _
      have hab : a ≠ b := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      have ham : a ∈ l := by rw [hl]; exact List.mem_cons_self ..
      have hbm : b ∈ l := by rw [hl, hr']; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      exact ⟨a, b, hab, (List.mem_filter.mp ham).2, (List.mem_filter.mp hbm).2⟩

-- THEOREM 2b: Circulant decomposition for ALL loopless copaving matroids of rank `r ≥ 3`
-- on `m` disjoint `r`-sets with `r + 1 ≤ m ≤ 2 * r`!
theorem rota_copaving_circulant {m r : Nat} (hr : r ≥ 3) (hlo : r + 1 ≤ m) (hhi : m ≤ 2 * r)
    (M : Matroid (m * r) r) (hcop : M.isCopaving) (hll : M.isLoopless) :
    ∃ ρ ρinv : Fin m → Fin m,
      (∀ i, ρinv (ρ i) = i) ∧ (∀ i, ρ (ρinv i) = i) ∧
      ∃ p : Fin m → Fin r → Fin r,
        (∀ i : Fin m, IsBijective (p i)) ∧
        (∀ j : Fin m, M.isBasis (relabelSub ρinv (circCol p j))) := by
  by_cases hm_eq : m = 2 * r
  · subst hm_eq
    by_cases hex2 : ∃ s0 : RectSpec (2 * r) r, M.isCircuit (rectSpecToSub s0) ∧ rectSpecCard s0 = 2
    · obtain ⟨s0, hc0, hk0⟩ := hex2
      obtain ⟨a, b, hab, hsa, hsb⟩ := exists_two_rows_of_card_two hk0
      let u0 : Fin (2 * r) := ⟨0, by omega⟩
      let ur : Fin (2 * r) := ⟨r, by omega⟩
      have hu_ne : u0 ≠ ur := fun h => by have := congrArg Fin.val h; simp [u0, ur] at this; omega
      obtain ⟨ρinv, ρ, hR, hL, hρa, hρb⟩ := exists_bij_two hab hu_ne
      let M' := M.relabelRows (by omega) ρ ρinv hL hR
      have hcop' := M.relabelRows_isCopaving (by omega) hcop ρ ρinv hL hR
      have hll' := M.relabelRows_isLoopless (by omega) hll ρ ρinv hL hR
      have h2circ' : 2 * r = 2 * r → ∀ s ∈ rectCircuits M', rectSpecCard s = 2 → Ncirc s ≤ 1 := by
        intro _ s hs hks
        have ⟨hcs, _⟩ := (mem_rectCircuits_iff M' s).mp hs
        let s0' : RectSpec (2 * r) r := fun i => s0 (ρ i)
        have hs0'_sub : relabelSub ρinv (rectSpecToSub s0') = rectSpecToSub s0 := by
          funext e
          let i : Fin (2 * r) := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm (2 * r) r ▸ e.isLt)⟩
          let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val (by omega)⟩
          have he : e = rectIdx i c := rectIdx_decomp (by omega) e
          rw [he, relabelSub_rectIdx, rectSpecToSub_rectIdx, rectSpecToSub_rectIdx]
          simp [s0', hR]
        have hs0'_circ : M'.isCircuit (rectSpecToSub s0') :=
          (M.relabelRows_isCircuit_iff (by omega) ρ ρinv hL hR _).mpr (hs0'_sub ▸ hc0)
        have hs0'_card : rectSpecCard s0' = 2 := by
          have hbij : IsBijective ρinv := ⟨fun x y h => by rw [← hR x, ← hR y, h], fun y => ⟨ρ y, hL y⟩⟩
          have h1 := subCard_relabelSub (by omega) hbij (rectSpecToSub s0')
          rw [hs0'_sub, subCard_rectSpecToSub (by omega), subCard_rectSpecToSub (by omega)] at h1
          omega
        have hseq : s = s0' :=
          copaving_at_most_one_two_circuit hr (by omega) M' hcop' hcs hs0'_circ hks hs0'_card
        subst hseq
        have h0' : (s0' u0).isSome = true := by dsimp only [s0']; rw [← hρa, hR]; exact hsa
        have hr' : (s0' ur).isSome = true := by dsimp only [s0']; rw [← hρb, hR]; exact hsb
        have hN0 := Ncirc_zero_of_antipodal (by omega) s0' h0' hr'
        omega
      obtain ⟨p, hbij_p, hbas_p⟩ := rota_copaving_circulant_core hr (by omega) (Nat.le_refl _) M' hcop' hll' h2circ'
      exact ⟨ρ, ρinv, hL, hR, p, hbij_p, hbas_p⟩
    · -- No size-2 rainbow circuit in `M` at `m = 2 * r` -> identity relabeling works!
      have h2circ : 2 * r = 2 * r → ∀ s ∈ rectCircuits M, rectSpecCard s = 2 → Ncirc s ≤ 1 := by
        intro _ s hs hks
        exact absurd ⟨s, ((mem_rectCircuits_iff M s).mp hs).1, hks⟩ hex2
      obtain ⟨p, hbij_p, hbas_p⟩ := rota_copaving_circulant_core hr (by omega) (Nat.le_refl _) M hcop hll h2circ
      refine ⟨id, id, fun _ => rfl, fun _ => rfl, p, hbij_p, fun j => ?_⟩
      rw [relabelSub_id (by omega)]; exact hbas_p j
  · -- `m < 2 * r` -> identity relabeling works directly!
    obtain ⟨p, hbij_p, hbas_p⟩ :=
      rota_copaving_circulant_core hr hlo hhi M hcop hll (fun h => absurd h hm_eq)
    refine ⟨id, id, fun _ => rfl, fun _ => rfl, p, hbij_p, fun j => ?_⟩
    rw [relabelSub_id (by omega)]; exact hbas_p j

-- ============================================================================
-- SECTION 10: DIRECT SUMS OF MATROIDS & THEOREMS 3a (`T ⊕ C`) AND 3b (`C₁ ⊕ C₂`)
-- ============================================================================

def rowSubset {n : Nat} (r : Fin n) : Subset (n * n) :=
  fun e => if _ : n > 0 then (e.val / n) == r.val else false

def projLeft {r₁ r₂ : Nat} (S : Subset ((r₁ + r₂) * (r₁ + r₂))) : Subset ((r₁ + r₂) * r₁) :=
  fun e =>
    if h1 : r₁ > 0 then
      let i : Fin (r₁ + r₂) := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₁ ▸ e.isLt)⟩
      let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
      S (gridIdx i ⟨c.val, by omega⟩)
    else false

def projRight {r₁ r₂ : Nat} (S : Subset ((r₁ + r₂) * (r₁ + r₂))) : Subset ((r₁ + r₂) * r₂) :=
  fun e =>
    if h2 : r₂ > 0 then
      let i : Fin (r₁ + r₂) := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₂ ▸ e.isLt)⟩
      let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
      S (gridIdx i ⟨r₁ + c.val, by omega⟩)
    else false

theorem projLeft_rectIdx {r₁ r₂ : Nat} (S : Subset ((r₁ + r₂) * (r₁ + r₂)))
    (i : Fin (r₁ + r₂)) (c : Fin r₁) :
    projLeft S (rectIdx i c) = S (gridIdx i ⟨c.val, by omega⟩) := by
  have h1 : r₁ > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r₁ + c.val) / r₁ = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h1, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r₁ + c.val) % r₁ = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [projLeft, rectIdx, h1, dite_true]
  have hi : (⟨(i.val * r₁ + c.val) / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₁ ▸ (rectIdx i c).isLt)⟩ : Fin (r₁ + r₂)) = i :=
    Fin.ext hdiv
  simp only [hi, hmod]

theorem projRight_rectIdx {r₁ r₂ : Nat} (S : Subset ((r₁ + r₂) * (r₁ + r₂)))
    (i : Fin (r₁ + r₂)) (c : Fin r₂) :
    projRight S (rectIdx i c) = S (gridIdx i ⟨r₁ + c.val, by omega⟩) := by
  have h2 : r₂ > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r₂ + c.val) / r₂ = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r₂ + c.val) % r₂ = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [projRight, rectIdx, h2, dite_true]
  have hi : (⟨(i.val * r₂ + c.val) / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₂ ▸ (rectIdx i c).isLt)⟩ : Fin (r₁ + r₂)) = i :=
    Fin.ext hdiv
  simp only [hi, hmod]

def combineSub {r₁ r₂ : Nat} (B₁ : Subset ((r₁ + r₂) * r₁)) (B₂ : Subset ((r₁ + r₂) * r₂)) :
    Subset ((r₁ + r₂) * (r₁ + r₂)) :=
  fun e =>
    if hn : r₁ + r₂ > 0 then
      let i : Fin (r₁ + r₂) := ⟨e.val / (r₁ + r₂), Nat.div_lt_of_lt_mul e.isLt⟩
      let c : Fin (r₁ + r₂) := ⟨e.val % (r₁ + r₂), Nat.mod_lt e.val hn⟩
      if hc : c.val < r₁ then B₁ (rectIdx i ⟨c.val, hc⟩)
      else B₂ (rectIdx i ⟨c.val - r₁, by omega⟩)
    else false

theorem combineSub_gridIdx {r₁ r₂ : Nat} (B₁ : Subset ((r₁ + r₂) * r₁)) (B₂ : Subset ((r₁ + r₂) * r₂))
    (i c : Fin (r₁ + r₂)) :
    combineSub B₁ B₂ (gridIdx i c) =
      if hc : c.val < r₁ then B₁ (rectIdx i ⟨c.val, hc⟩) else B₂ (rectIdx i ⟨c.val - r₁, by omega⟩) := by
  have hn : r₁ + r₂ > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hdiv : (i.val * (r₁ + r₂) + c.val) / (r₁ + r₂) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * (r₁ + r₂) + c.val) % (r₁ + r₂) = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [combineSub, gridIdx, hn, dite_true]
  have hi : (⟨(i.val * (r₁ + r₂) + c.val) / (r₁ + r₂), Nat.div_lt_of_lt_mul (gridIdx i c).isLt⟩ : Fin (r₁ + r₂)) = i :=
    Fin.ext hdiv
  simp only [hi, hmod]

theorem subCard_eq_projLeft_add_projRight {r₁ r₂ : Nat} (h1 : r₁ > 0) (h2 : r₂ > 0)
    (S : Subset ((r₁ + r₂) * (r₁ + r₂))) :
    subCard S = subCard (projLeft S) + subCard (projRight S) := by
  have hn : r₁ + r₂ > 0 := by omega
  let l := (List.finRange ((r₁ + r₂) * (r₁ + r₂))).filter S
  let lL : List (Fin ((r₁ + r₂) * (r₁ + r₂))) := ((List.finRange ((r₁ + r₂) * r₁)).filter (projLeft S)).map (fun e =>
    @gridIdx (r₁ + r₂) ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e.isLt (Nat.mul_comm _ _))⟩
            ⟨e.val % r₁, by have := Nat.mod_lt e.val h1; omega⟩)
  let lR : List (Fin ((r₁ + r₂) * (r₁ + r₂))) := ((List.finRange ((r₁ + r₂) * r₂)).filter (projRight S)).map (fun e =>
    @gridIdx (r₁ + r₂) ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq e.isLt (Nat.mul_comm _ _))⟩
            ⟨r₁ + e.val % r₂, by have := Nat.mod_lt e.val h2; omega⟩)
  have hndL : lL.Nodup := nodup_map_of_inj ((List.nodup_finRange _).filter _) (fun a _ b _ hab => by
    have ⟨hr', hc'⟩ := gridIdx_inj hab
    have hdiv : a.val / r₁ = b.val / r₁ := congrArg (fun z : Fin (r₁ + r₂) => z.val) hr'
    have hmod : a.val % r₁ = b.val % r₁ := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
    apply Fin.ext
    have ha := Nat.div_add_mod a.val r₁
    have hb := Nat.div_add_mod b.val r₁
    rw [hdiv, hmod] at ha; omega)
  have hndR : lR.Nodup := nodup_map_of_inj ((List.nodup_finRange _).filter _) (fun a _ b _ hab => by
    have ⟨hr', hc'⟩ := gridIdx_inj hab
    have hdiv : a.val / r₂ = b.val / r₂ := congrArg (fun z : Fin (r₁ + r₂) => z.val) hr'
    have hmod : r₁ + a.val % r₂ = r₁ + b.val % r₂ := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
    have hmod' : a.val % r₂ = b.val % r₂ := by omega
    apply Fin.ext
    have ha := Nat.div_add_mod a.val r₂
    have hb := Nat.div_add_mod b.val r₂
    rw [hdiv, hmod'] at ha; omega)
  have hdisj : ∀ x ∈ lL, ∀ y ∈ lR, x ≠ y := by
    intro x hx y hy hxy; subst hxy
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
    have heq := ha.trans hb.symm
    have hc : a.val % r₁ = r₁ + b.val % r₂ := congrArg (fun z : Fin (r₁ + r₂) => z.val) (gridIdx_inj heq).2
    have ha_lt := Nat.mod_lt a.val h1
    omega
  have hnd_app : (lL ++ lR).Nodup := List.nodup_append.mpr ⟨hndL, hndR, hdisj⟩
  have hsub1 : ∀ x ∈ l, x ∈ lL ++ lR := by
    intro x hx
    have hsx := (List.mem_filter.mp hx).2
    let i : Fin (r₁ + r₂) := ⟨x.val / (r₁ + r₂), Nat.div_lt_of_lt_mul x.isLt⟩
    let c : Fin (r₁ + r₂) := ⟨x.val % (r₁ + r₂), Nat.mod_lt x.val hn⟩
    have hx_eq : x = gridIdx i c := gridIdx_decomp hn x
    by_cases hc : c.val < r₁
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨rectIdx i ⟨c.val, hc⟩, ?_, ?_⟩)
      · refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        rw [projLeft_rectIdx]; exact hx_eq ▸ hsx
      · have hdiv : (i.val * r₁ + c.val) / r₁ = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h1, Nat.div_eq_of_lt hc, Nat.add_zero]
        have hmod : (i.val * r₁ + c.val) % r₁ = c.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        rw [hx_eq]; congr 1 <;> exact Fin.ext (by assumption)
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨rectIdx i ⟨c.val - r₁, by omega⟩, ?_, ?_⟩)
      · refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        rw [projRight_rectIdx]
        have hce : (⟨r₁ + (c.val - r₁), by omega⟩ : Fin (r₁ + r₂)) = c := Fin.ext (by show r₁ + (c.val - r₁) = c.val; omega)
        rw [hce]; exact hx_eq ▸ hsx
      · have hsub_lt : c.val - r₁ < r₂ := by omega
        have hdiv : (i.val * r₂ + (c.val - r₁)) / r₂ = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt hsub_lt, Nat.add_zero]
        have hmod : (i.val * r₂ + (c.val - r₁)) % r₂ = c.val - r₁ := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
        calc @gridIdx (r₁ + r₂)
              ⟨(rectIdx i ⟨c.val - r₁, hsub_lt⟩).val / r₂, _⟩
              ⟨r₁ + (rectIdx i ⟨c.val - r₁, hsub_lt⟩).val % r₂, _⟩
            = gridIdx i c := by
              congr 1
              · exact Fin.ext hdiv
              · exact Fin.ext (by show r₁ + (i.val * r₂ + (c.val - r₁)) % r₂ = c.val; rw [hmod]; omega)
          _ = x := hx_eq.symm
  have hsub2 : ∀ x ∈ lL ++ lR, x ∈ l := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl hxL =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxL
      have hpe := (List.mem_filter.mp he).2
      simp only [projLeft, h1, dite_true] at hpe
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hpe⟩
    | inr hxR =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxR
      have hpe := (List.mem_filter.mp he).2
      simp only [projRight, h2, dite_true] at hpe
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hpe⟩
  have hle1 := nodup_length_le_of_subset l (lL ++ lR) ((List.nodup_finRange _).filter _) hsub1
  have hle2 := nodup_length_le_of_subset (lL ++ lR) l hnd_app hsub2
  have hlen : (lL ++ lR).length = subCard (projLeft S) + subCard (projRight S) := by
    rw [List.length_append, List.length_map, List.length_map]; rfl
  show l.length = subCard (projLeft S) + subCard (projRight S)
  omega

-- Direct sum `M₁ ⊕ M₂` on the `(r₁ + r₂) × (r₁ + r₂)` Rota grid!
def Matroid.directSumGrid {r₁ r₂ : Nat} (h1 : r₁ > 0) (h2 : r₂ > 0)
    (M₁ : Matroid ((r₁ + r₂) * r₁) r₁) (M₂ : Matroid ((r₁ + r₂) * r₂) r₂) :
    Matroid ((r₁ + r₂) * (r₁ + r₂)) (r₁ + r₂) where
  isBasis S := M₁.isBasis (projLeft S) ∧ M₂.isBasis (projRight S)
  card_eq S hS := by
    rw [subCard_eq_projLeft_add_projRight h1 h2 S, M₁.card_eq _ hS.1, M₂.card_eq _ hS.2]
  nonempty := by
    obtain ⟨B₁, hB₁⟩ := M₁.nonempty
    obtain ⟨B₂, hB₂⟩ := M₂.nonempty
    refine ⟨combineSub B₁ B₂, ?_, ?_⟩
    · have heq : projLeft (combineSub B₁ B₂) = B₁ := by
        funext e
        let i : Fin (r₁ + r₂) := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₁ ▸ e.isLt)⟩
        let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
        have he : e = rectIdx i c := rectIdx_decomp h1 e
        rw [he, projLeft_rectIdx, combineSub_gridIdx]
        simp only [c.isLt, dite_true]
      rwa [heq]
    · have heq : projRight (combineSub B₁ B₂) = B₂ := by
        funext e
        let i : Fin (r₁ + r₂) := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₂ ▸ e.isLt)⟩
        let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
        have he : e = rectIdx i c := rectIdx_decomp h2 e
        rw [he, projRight_rectIdx, combineSub_gridIdx]
        have hnot : ¬ (r₁ + c.val < r₁) := by omega
        simp only [hnot, dite_false]
        have hc' : (⟨r₁ + c.val - r₁, by omega⟩ : Fin r₂) = c := Fin.ext (by show r₁ + c.val - r₁ = c.val; omega)
        rw [hc']
      rwa [heq]
  exchange B₁ B₂ hB₁ hB₂ x hx1 hx2 := by
    have hn : r₁ + r₂ > 0 := by omega
    let ix : Fin (r₁ + r₂) := ⟨x.val / (r₁ + r₂), Nat.div_lt_of_lt_mul x.isLt⟩
    let cx : Fin (r₁ + r₂) := ⟨x.val % (r₁ + r₂), Nat.mod_lt x.val hn⟩
    have hx_eq : x = gridIdx ix cx := gridIdx_decomp hn x
    by_cases hcx : cx.val < r₁
    · -- Exchange inside `M₁` (`projLeft`), leaving `projRight` unchanged!
      let xL : Fin ((r₁ + r₂) * r₁) := rectIdx ix ⟨cx.val, hcx⟩
      have hx1L : projLeft B₁ xL = true := by rw [projLeft_rectIdx]; exact hx_eq ▸ hx1
      have hx2L : projLeft B₂ xL = false := by rw [projLeft_rectIdx]; exact hx_eq ▸ hx2
      obtain ⟨yL, hy2L, hy1L, hbasL⟩ := M₁.exchange _ _ hB₁.1 hB₂.1 xL hx1L hx2L
      let iy : Fin (r₁ + r₂) := ⟨yL.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₁ ▸ yL.isLt)⟩
      let cy : Fin r₁ := ⟨yL.val % r₁, Nat.mod_lt yL.val h1⟩
      have hyL_eq : yL = rectIdx iy cy := rectIdx_decomp h1 yL
      let y : Fin ((r₁ + r₂) * (r₁ + r₂)) := gridIdx iy ⟨cy.val, by omega⟩
      have hy2 : B₂ y = true := by rw [hyL_eq, projLeft_rectIdx] at hy2L; exact hy2L
      have hy1 : B₁ y = false := by rw [hyL_eq, projLeft_rectIdx] at hy1L; exact hy1L
      refine ⟨y, hy2, hy1, ?_, ?_⟩
      · have heqL : projLeft (sInsert (sErase B₁ x) y) = sInsert (sErase (projLeft B₁) xL) yL := by
          funext e
          let i : Fin (r₁ + r₂) := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₁ ▸ e.isLt)⟩
          let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
          have he : e = rectIdx i c := rectIdx_decomp h1 e
          rw [he, projLeft_rectIdx]
          have hy_iff : gridIdx i ⟨c.val, by omega⟩ = y ↔ rectIdx i c = yL := by
            constructor
            · intro h; have ⟨hr', hc'⟩ := gridIdx_inj h
              have hcval : c.val = cy.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
              rw [hyL_eq, hr', Fin.ext hcval]
            · intro h; rw [hyL_eq] at h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hcval : c.val = cy.val := congrArg (fun z : Fin r₁ => z.val) hc'
              dsimp only [y]; rw [hr']; congr 1; exact Fin.ext hcval
          have hx_iff : gridIdx i ⟨c.val, by omega⟩ = x ↔ rectIdx i c = xL := by
            constructor
            · intro h; rw [hx_eq] at h; have ⟨hr', hc'⟩ := gridIdx_inj h
              have hcval : c.val = cx.val := congrArg Fin.val hc'
              dsimp only [xL]; rw [hr']; congr 1; exact Fin.ext hcval
            · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hcval : c.val = cx.val := congrArg Fin.val hc'
              rw [hx_eq, hr']; congr 1; exact Fin.ext hcval
          by_cases hey : rectIdx i c = yL
          · rw [hy_iff.mpr hey, sInsert_self, hey, sInsert_self]
          · have hny : gridIdx i ⟨c.val, by omega⟩ ≠ y := fun h => hey (hy_iff.mp h)
            rw [sInsert_ne _ hny, sInsert_ne _ hey]
            by_cases hex : rectIdx i c = xL
            · rw [hx_iff.mpr hex, sErase_self, hex, sErase_self]
            · have hnx : gridIdx i ⟨c.val, by omega⟩ ≠ x := fun h => hex (hx_iff.mp h)
              rw [sErase_ne _ hnx, sErase_ne _ hex, projLeft_rectIdx]
        rwa [heqL]
      · have heqR : projRight (sInsert (sErase B₁ x) y) = projRight B₁ := by
          funext e
          let i : Fin (r₁ + r₂) := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₂ ▸ e.isLt)⟩
          let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
          have he : e = rectIdx i c := rectIdx_decomp h2 e
          rw [he, projRight_rectIdx, projRight_rectIdx]
          have hny : gridIdx i ⟨r₁ + c.val, by omega⟩ ≠ y := fun h => by
            have hv : r₁ + c.val = cy.val := congrArg Fin.val (gridIdx_inj h).2
            have hlt : cy.val < r₁ := cy.isLt; omega
          have hnx : gridIdx i ⟨r₁ + c.val, by omega⟩ ≠ x := fun h => by
            rw [hx_eq] at h
            have hv : r₁ + c.val = cx.val := congrArg Fin.val (gridIdx_inj h).2
            omega
          rw [sInsert_ne _ hny, sErase_ne _ hnx]
        rw [heqR]; exact hB₁.2
    · -- Exchange inside `M₂` (`projRight`), leaving `projLeft` unchanged!
      let xR : Fin ((r₁ + r₂) * r₂) := rectIdx ix ⟨cx.val - r₁, by have := cx.isLt; omega⟩
      have hce : (⟨r₁ + (cx.val - r₁), by have := cx.isLt; omega⟩ : Fin (r₁ + r₂)) = cx :=
        Fin.ext (by show r₁ + (cx.val - r₁) = cx.val; omega)
      have hx1R : projRight B₁ xR = true := by rw [projRight_rectIdx, hce]; exact hx_eq ▸ hx1
      have hx2R : projRight B₂ xR = false := by rw [projRight_rectIdx, hce]; exact hx_eq ▸ hx2
      obtain ⟨yR, hy2R, hy1R, hbasR⟩ := M₂.exchange _ _ hB₁.2 hB₂.2 xR hx1R hx2R
      let iy : Fin (r₁ + r₂) := ⟨yR.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₂ ▸ yR.isLt)⟩
      let cy : Fin r₂ := ⟨yR.val % r₂, Nat.mod_lt yR.val h2⟩
      have hyR_eq : yR = rectIdx iy cy := rectIdx_decomp h2 yR
      let y : Fin ((r₁ + r₂) * (r₁ + r₂)) := gridIdx iy ⟨r₁ + cy.val, by omega⟩
      have hy2 : B₂ y = true := by rw [hyR_eq, projRight_rectIdx] at hy2R; exact hy2R
      have hy1 : B₁ y = false := by rw [hyR_eq, projRight_rectIdx] at hy1R; exact hy1R
      refine ⟨y, hy2, hy1, ?_, ?_⟩
      · have heqL : projLeft (sInsert (sErase B₁ x) y) = projLeft B₁ := by
          funext e
          let i : Fin (r₁ + r₂) := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₁ ▸ e.isLt)⟩
          let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
          have he : e = rectIdx i c := rectIdx_decomp h1 e
          rw [he, projLeft_rectIdx, projLeft_rectIdx]
          have hny : gridIdx i ⟨c.val, by omega⟩ ≠ y := fun h => by
            have hv : c.val = r₁ + cy.val := congrArg Fin.val (gridIdx_inj h).2
            have hlt : c.val < r₁ := c.isLt; omega
          have hnx : gridIdx i ⟨c.val, by omega⟩ ≠ x := fun h => by
            have h' : gridIdx i ⟨c.val, by omega⟩ = gridIdx ix cx := h.trans hx_eq
            have hv : c.val = cx.val := congrArg Fin.val (gridIdx_inj h').2
            have hlt : c.val < r₁ := c.isLt; omega
          rw [sInsert_ne _ hny, sErase_ne _ hnx]
        rw [heqL]; exact hB₁.1
      · have heqR : projRight (sInsert (sErase B₁ x) y) = sInsert (sErase (projRight B₁) xR) yR := by
          funext e
          let i : Fin (r₁ + r₂) := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₂ ▸ e.isLt)⟩
          let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
          have he : e = rectIdx i c := rectIdx_decomp h2 e
          rw [he, projRight_rectIdx]
          have hy_iff : gridIdx i ⟨r₁ + c.val, by omega⟩ = y ↔ rectIdx i c = yR := by
            constructor
            · intro h; have ⟨hr', hc'⟩ := gridIdx_inj h
              have hcval : r₁ + c.val = r₁ + cy.val := congrArg Fin.val hc'
              rw [hyR_eq, hr']; congr 1; exact Fin.ext (by omega)
            · intro h; rw [hyR_eq] at h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hcval : c.val = cy.val := congrArg Fin.val hc'
              dsimp only [y]; rw [hr']; congr 1; exact Fin.ext (by show r₁ + c.val = r₁ + cy.val; omega)
          have hx_iff : gridIdx i ⟨r₁ + c.val, by omega⟩ = x ↔ rectIdx i c = xR := by
            constructor
            · intro h; have h' : gridIdx i ⟨r₁ + c.val, by omega⟩ = gridIdx ix cx := h.trans hx_eq
              have ⟨hr', hc'⟩ := gridIdx_inj h'
              have hcval : r₁ + c.val = cx.val := congrArg Fin.val hc'
              dsimp only [xR]; rw [hr']; congr 1; exact Fin.ext (by show c.val = cx.val - r₁; omega)
            · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hcval : c.val = cx.val - r₁ := congrArg (fun z : Fin r₂ => z.val) hc'
              calc gridIdx i ⟨r₁ + c.val, by omega⟩ = gridIdx ix cx := by
                    rw [hr']; congr 1; exact Fin.ext (by show r₁ + c.val = cx.val; omega)
                _ = x := hx_eq.symm
          by_cases hey : rectIdx i c = yR
          · rw [hy_iff.mpr hey, sInsert_self, hey, sInsert_self]
          · have hny : gridIdx i ⟨r₁ + c.val, by omega⟩ ≠ y := fun h => hey (hy_iff.mp h)
            rw [sInsert_ne _ hny, sInsert_ne _ hey]
            by_cases hex : rectIdx i c = xR
            · rw [hx_iff.mpr hex, sErase_self, hex, sErase_self]
            · have hnx : gridIdx i ⟨r₁ + c.val, by omega⟩ ≠ x := fun h => hex (hx_iff.mp h)
              rw [sErase_ne _ hnx, sErase_ne _ hex, projRight_rectIdx]
        rwa [heqR]

-- Stitch two complementary circulant decompositions `(p₁, p₂)` along a shared row relabeling `ρ`
-- into a single `(r₁ + r₂) × (r₁ + r₂)` Rota permutation matrix!
def combineCircPerms {r₁ r₂ : Nat} (h1 : r₁ > 0) (h2 : r₂ > 0)
    (ρinv : Fin (r₁ + r₂) → Fin (r₁ + r₂))
    (p₁ : Fin (r₁ + r₂) → Fin r₁ → Fin r₁)
    (p₂ : Fin (r₁ + r₂) → Fin r₂ → Fin r₂) :
    Fin (r₁ + r₂) → Fin (r₁ + r₂) → Fin (r₁ + r₂) :=
  fun i j =>
    let d := cycSub (ρinv i) j
    if hd : d < r₂ then
      ⟨r₁ + (p₂ (ρinv i) ⟨d, hd⟩).val, by omega⟩
    else
      ⟨(p₁ (ρinv i) ⟨d - r₂, by have := cycSub_lt (by omega) (ρinv i) j; omega⟩).val, by omega⟩

theorem combineCircPerms_spec {r₁ r₂ : Nat} (h1 : r₁ > 0) (h2 : r₂ > 0)
    (ρinv : Fin (r₁ + r₂) → Fin (r₁ + r₂))
    (p₁ : Fin (r₁ + r₂) → Fin r₁ → Fin r₁) (hp1 : ∀ i, IsBijective (p₁ i))
    (p₂ : Fin (r₁ + r₂) → Fin r₂ → Fin r₂) (hp2 : ∀ i, IsBijective (p₂ i)) :
    (∀ i, IsBijective (combineCircPerms h1 h2 ρinv p₁ p₂ i)) ∧
    (∀ j, projLeft (colSubset (combineCircPerms h1 h2 ρinv p₁ p₂) j) =
          relabelSub ρinv (circCol p₁ (cycAdd (by omega) j r₂))) ∧
    (∀ j, projRight (colSubset (combineCircPerms h1 h2 ρinv p₁ p₂) j) =
          relabelSub ρinv (circCol p₂ j)) := by
  have hm : r₁ + r₂ > 0 := by omega
  let p := combineCircPerms h1 h2 ρinv p₁ p₂
  refine ⟨?_, ?_, ?_⟩
  · intro i
    apply isBijective_of_inj_fin
    intro j₁ j₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [p, combineCircPerms] at hv
    by_cases hd1 : cycSub (ρinv i) j₁ < r₂ <;> by_cases hd2 : cycSub (ρinv i) j₂ < r₂
    · simp only [hd1, hd2, dite_true] at hv
      have hpe : p₂ (ρinv i) ⟨cycSub (ρinv i) j₁, hd1⟩ = p₂ (ρinv i) ⟨cycSub (ρinv i) j₂, hd2⟩ :=
        Fin.ext (by omega)
      have hde : cycSub (ρinv i) j₁ = cycSub (ρinv i) j₂ := congrArg Fin.val ((hp2 (ρinv i)).1 _ _ hpe)
      exact cycSub_inj_right hm hde
    · simp only [hd1, hd2, dite_true, dite_false] at hv
      have := (p₁ (ρinv i) ⟨cycSub (ρinv i) j₂ - r₂, by have := cycSub_lt hm (ρinv i) j₂; omega⟩).isLt
      omega
    · simp only [hd1, hd2, dite_true, dite_false] at hv
      have := (p₁ (ρinv i) ⟨cycSub (ρinv i) j₁ - r₂, by have := cycSub_lt hm (ρinv i) j₁; omega⟩).isLt
      omega
    · simp only [hd1, hd2, dite_false] at hv
      have hpe : p₁ (ρinv i) ⟨cycSub (ρinv i) j₁ - r₂, by have := cycSub_lt hm (ρinv i) j₁; omega⟩ =
                 p₁ (ρinv i) ⟨cycSub (ρinv i) j₂ - r₂, by have := cycSub_lt hm (ρinv i) j₂; omega⟩ :=
        Fin.ext hv
      have hde_sub : cycSub (ρinv i) j₁ - r₂ = cycSub (ρinv i) j₂ - r₂ :=
        congrArg Fin.val ((hp1 (ρinv i)).1 _ _ hpe)
      have hde : cycSub (ρinv i) j₁ = cycSub (ρinv i) j₂ := by omega
      exact cycSub_inj_right hm hde
  · intro j
    funext e
    let i : Fin (r₁ + r₂) := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₁ ▸ e.isLt)⟩
    let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
    have he : e = rectIdx i c := rectIdx_decomp h1 e
    rw [he, projLeft_rectIdx, colSubset_gridIdx, relabelSub_rectIdx, circCol_rectIdx]
    have hstep := cycSub_cycAdd_step hm (ρinv i) j r₂ (by omega)
    have hsub_m : r₁ + r₂ - r₂ = r₁ := by omega
    rw [hsub_m] at hstep
    have hd_lt : cycSub (ρinv i) j < r₁ + r₂ := cycSub_lt hm (ρinv i) j
    dsimp only [p, combineCircPerms]
    by_cases hd : cycSub (ρinv i) j < r₂
    · simp only [hd, dite_true]
      have hstep_val : cycSub (ρinv i) (cycAdd hm j r₂) = cycSub (ρinv i) j + r₁ := by
        rw [hstep, Nat.mod_eq_of_lt (by omega)]
      have hnot : ¬ (cycSub (ρinv i) (cycAdd hm j r₂) < r₁) := by omega
      simp only [hnot, dite_false]
      apply beq_fin_false_of_ne
      intro h; have hv : r₁ + (p₂ (ρinv i) ⟨cycSub (ρinv i) j, hd⟩).val = c.val := congrArg Fin.val h
      have hclt : c.val < r₁ := c.isLt; omega
    · simp only [hd, dite_false]
      have hstep_val : cycSub (ρinv i) (cycAdd hm j r₂) = cycSub (ρinv i) j - r₂ := by
        have h1' : cycSub (ρinv i) j + r₁ = (cycSub (ρinv i) j - r₂) + (r₁ + r₂) := by omega
        rw [hstep, h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hlt : cycSub (ρinv i) (cycAdd hm j r₂) < r₁ := by omega
      simp only [hlt, dite_true]
      have hfin : (⟨cycSub (ρinv i) (cycAdd hm j r₂), hlt⟩ : Fin r₁) = ⟨cycSub (ρinv i) j - r₂, by omega⟩ :=
        Fin.ext hstep_val
      rw [hfin]
      by_cases hpc : p₁ (ρinv i) ⟨cycSub (ρinv i) j - r₂, by omega⟩ = c
      · have heq_g : (⟨(p₁ (ρinv i) ⟨cycSub (ρinv i) j - r₂, by omega⟩).val, by omega⟩ : Fin (r₁ + r₂)) = ⟨c.val, by omega⟩ :=
          Fin.ext (congrArg (fun z : Fin r₁ => z.val) hpc)
        rw [heq_g, hpc]; simp
      · have hne_g : (⟨(p₁ (ρinv i) ⟨cycSub (ρinv i) j - r₂, by omega⟩).val, by omega⟩ : Fin (r₁ + r₂)) ≠ ⟨c.val, by omega⟩ :=
          fun h => hpc (Fin.ext (congrArg (fun z : Fin (r₁ + r₂) => z.val) h))
        rw [beq_fin_false_of_ne hne_g, beq_fin_false_of_ne hpc]
  · intro j
    funext e
    let i : Fin (r₁ + r₂) := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm (r₁ + r₂) r₂ ▸ e.isLt)⟩
    let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
    have he : e = rectIdx i c := rectIdx_decomp h2 e
    rw [he, projRight_rectIdx, colSubset_gridIdx, relabelSub_rectIdx, circCol_rectIdx]
    dsimp only [p, combineCircPerms]
    by_cases hd : cycSub (ρinv i) j < r₂
    · simp only [hd, dite_true]
      by_cases hpc : p₂ (ρinv i) ⟨cycSub (ρinv i) j, hd⟩ = c
      · have heq_g : (⟨r₁ + (p₂ (ρinv i) ⟨cycSub (ρinv i) j, hd⟩).val, by omega⟩ : Fin (r₁ + r₂)) = ⟨r₁ + c.val, by omega⟩ :=
          Fin.ext (by show r₁ + (p₂ (ρinv i) ⟨cycSub (ρinv i) j, hd⟩).val = r₁ + c.val; rw [congrArg Fin.val hpc])
        rw [heq_g, hpc]; simp
      · have hne_g : (⟨r₁ + (p₂ (ρinv i) ⟨cycSub (ρinv i) j, hd⟩).val, by omega⟩ : Fin (r₁ + r₂)) ≠ ⟨r₁ + c.val, by omega⟩ :=
          fun h => hpc (Fin.ext (by have hv : r₁ + (p₂ (ρinv i) ⟨cycSub (ρinv i) j, hd⟩).val = r₁ + c.val := congrArg Fin.val h; omega))
        rw [beq_fin_false_of_ne hne_g, beq_fin_false_of_ne hpc]
    · simp only [hd, dite_false]
      apply beq_fin_false_of_ne
      intro h; have hv : (p₁ (ρinv i) ⟨cycSub (ρinv i) j - r₂, by have := cycSub_lt hm (ρinv i) j; omega⟩).val = r₁ + c.val :=
        congrArg Fin.val h
      have hlt := (p₁ (ρinv i) ⟨cycSub (ρinv i) j - r₂, by have := cycSub_lt hm (ρinv i) j; omega⟩).isLt
      omega


-- ============================================================================
-- SECTION 11: AVOIDANCE MATCHING LEMMA & COPAVING SINGLE-FORBIDDEN-ELEMENT LEMMA
-- ============================================================================

theorem ite_pos {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

theorem ite_neg {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

theorem dite_pos {α : Sort _} {P : Prop} [Decidable P] {a : P → α} {b : ¬ P → α} (h : P) :
    (if h' : P then a h' else b h') = a h := by
  split
  · rfl
  · contradiction

theorem subCard_insert_le {N : Nat} (S : Subset N) (x : Fin N) :
    subCard (sInsert S x) ≤ subCard S + 1 := by
  cases hx : S x
  · have h := subCard_insert_of_false S x hx; omega
  · have heq : sInsert S x = S := by
      funext e
      by_cases hex : e = x
      · subst hex; rw [sInsert_self, hx]
      · exact sInsert_ne S hex
    rw [heq]; omega

theorem Matroid.isIndep_of_sub {N r : Nat} (M : Matroid N r) {S T : Subset N}
    (hT : M.isIndep T) (hsub : isSub S T) : M.isIndep S := by
  obtain ⟨B, hB, hTB⟩ := hT
  exact ⟨B, hB, fun e he => hTB e (hsub e he)⟩

theorem Matroid.isBasis_of_isIndep_card {N r : Nat} (M : Matroid N r) {S : Subset N}
    (hS : M.isIndep S) (hcard : subCard S = r) : M.isBasis S := by
  obtain ⟨B, hB, hSB⟩ := hS
  have heq : S = B := eq_of_isSub_of_card_eq hSB (hcard.trans (M.card_eq B hB).symm)
  exact heq ▸ hB

theorem Matroid.exists_circuit_sub {N r : Nat} (M : Matroid N r) (S : Subset N)
    (hdep : ¬ M.isIndep S) : ∃ C : Subset N, M.isCircuit C ∧ isSub C S := by
  let P : Subset N → Prop := fun C => ¬ M.isIndep C ∧ isSub C S
  have hleN : ∀ C : Subset N, subCard C ≤ N := fun C => by
    have h1 := List.length_filter_le C (List.finRange N)
    rw [List.length_finRange] at h1; exact h1
  obtain ⟨C, hPC, hmax⟩ := exists_max_nat P (fun C => N - subCard C) N
    (fun _ _ => by omega) ⟨S, hdep, fun _ h => h⟩
  refine ⟨C, ⟨hPC.1, fun x hx => Classical.byContradiction fun hdep' => ?_⟩, hPC.2⟩
  have hsub' : isSub (sErase C x) S := fun e he => by
    by_cases hex : e = x
    · subst hex; rw [sErase_self] at he; cases he
    · exact hPC.2 e (by rwa [sErase_ne C hex] at he)
  have hle := hmax (sErase C x) ⟨hdep', hsub'⟩
  have her := subCard_erase_of_true C x hx
  have hCN := hleN C
  omega

def finSwap {r : Nat} (a b : Fin r) : Fin r → Fin r :=
  fun u => if u == a then b else if u == b then a else u

theorem finSwap_invol {r : Nat} (a b u : Fin r) : finSwap a b (finSwap a b u) = u := by
  dsimp only [finSwap]
  by_cases hua : u = a
  · rw [hua, BEq.rfl]; simp only [↓reduceIte]
    by_cases hba : b = a
    · rw [hba, BEq.rfl]; simp
    · rw [beq_fin_false_of_ne hba]; simp
  · rw [beq_fin_false_of_ne hua]; simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hub : u = b
    · rw [hub, BEq.rfl]; simp
    · rw [beq_fin_false_of_ne hub]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [beq_fin_false_of_ne hua, beq_fin_false_of_ne hub]; simp

theorem finSwap_bij {r : Nat} (a b : Fin r) : IsBijective (finSwap a b) := by
  refine ⟨fun x y h => ?_, fun y => ⟨finSwap a b y, finSwap_invol a b y⟩⟩
  have h' := congrArg (finSwap a b) h
  rwa [finSwap_invol, finSwap_invol] at h'

theorem isBijective_comp {α β γ : Type} {f : α → β} {g : β → γ}
    (hf : IsBijective f) (hg : IsBijective g) : IsBijective (fun x => g (f x)) :=
  ⟨fun a b h => hf.1 a b (hg.1 _ _ h), fun z => by
    obtain ⟨y, hy⟩ := hg.2 z
    obtain ⟨x, hx⟩ := hf.2 y
    exact ⟨x, by dsimp only; rw [hx, hy]⟩⟩

def optHit {r : Nat} (f : Fin r → Option (Fin r)) (π : Fin r → Fin r) (u : Fin r) : Bool :=
  match f u with
  | none => false
  | some v => v == π u

theorem optHit_eq_true {r : Nat} (f : Fin r → Option (Fin r)) (π : Fin r → Fin r) (u : Fin r) :
    optHit f π u = true ↔ f u = some (π u) := by
  dsimp only [optHit]
  cases hfu : f u with
  | none => simp
  | some v => simp only [beq_fin_eq, Option.some.injEq]

def optBadCount {r : Nat} (f : Fin r → Option (Fin r)) (π : Fin r → Fin r) : Nat :=
  ((List.finRange r).filter (optHit f π)).length

theorem exists_perm_avoiding_option {r : Nat}
    (f : Fin r → Option (Fin r))
    (hnot : ¬ ∃ v : Fin r, ∀ u : Fin r, f u = some v) :
    ∃ π : Fin r → Fin r, IsBijective π ∧ ∀ u : Fin r, f u ≠ some (π u) := by
  have hle_r : ∀ π : Fin r → Fin r, optBadCount f π ≤ r := fun π => by
    have h1 := List.length_filter_le (optHit f π) (List.finRange r)
    rw [List.length_finRange] at h1; exact h1
  obtain ⟨π, hπ_bij, hmax⟩ := exists_max_nat
    (fun π : Fin r → Fin r => IsBijective π)
    (fun π => r - optBadCount f π)
    r
    (fun _ _ => by omega)
    ⟨id, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  refine ⟨π, hπ_bij, ?_⟩
  by_cases hbad : optBadCount f π = 0
  · intro u hfu
    have hhit : optHit f π u = true := (optHit_eq_true f π u).mpr hfu
    have hmem : u ∈ (List.finRange r).filter (optHit f π) :=
      List.mem_filter.mpr ⟨List.mem_finRange u, hhit⟩
    have hpos : 0 < optBadCount f π := List.length_pos_of_mem hmem
    omega
  · exfalso
    have hpos : 0 < ((List.finRange r).filter (optHit f π)).length := by
      dsimp only [optBadCount] at hbad; omega
    obtain ⟨u₀, hu₀_mem⟩ := List.exists_mem_of_length_pos hpos
    have hu₀_hit : f u₀ = some (π u₀) := (optHit_eq_true f π u₀).mp (List.mem_filter.mp hu₀_mem).2
    have hex1 : ∃ u₁ : Fin r, f u₁ ≠ some (π u₀) :=
      Classical.byContradiction fun h => hnot ⟨π u₀, fun u =>
        Classical.byContradiction fun hne => h ⟨u, hne⟩⟩
    obtain ⟨u₁, hu₁_ne⟩ := hex1
    have hu01 : u₀ ≠ u₁ := fun h => hu₁_ne (h ▸ hu₀_hit)
    let π' : Fin r → Fin r := fun u => π (finSwap u₀ u₁ u)
    have hπ'_bij : IsBijective π' := isBijective_comp (finSwap_bij u₀ u₁) hπ_bij
    have hπ'_u0 : π' u₀ = π u₁ := by simp [π', finSwap]
    have hπ'_u1 : π' u₁ = π u₀ := by
      dsimp only [π', finSwap]
      rw [beq_fin_false_of_ne (Ne.symm hu01)]; simp
    have hπ'_other : ∀ u, u ≠ u₀ → u ≠ u₁ → π' u = π u := fun u h0 h1 => by
      dsimp only [π', finSwap]
      rw [beq_fin_false_of_ne h0, beq_fin_false_of_ne h1]; simp
    have hpi_ne : π u₁ ≠ π u₀ := fun h => hu01 (hπ_bij.1 u₁ u₀ h).symm
    have hgood0 : optHit f π' u₀ = false := by
      cases hh : optHit f π' u₀
      · rfl
      · have h1 := (optHit_eq_true f π' u₀).mp hh
        rw [hu₀_hit, hπ'_u0, Option.some.injEq] at h1
        exact absurd h1.symm hpi_ne
    have hgood1 : optHit f π' u₁ = false := by
      cases hh : optHit f π' u₁
      · rfl
      · have h1 := (optHit_eq_true f π' u₁).mp hh
        rw [hπ'_u1] at h1
        exact absurd h1 hu₁_ne
    have hsub : ∀ u ∈ List.finRange r, optHit f π' u = true → optHit f π u = true := by
      intro u _ hu'
      by_cases h0 : u = u₀
      · subst h0; rw [hgood0] at hu'; cases hu'
      · by_cases h1 : u = u₁
        · subst h1; rw [hgood1] at hu'; cases hu'
        · rw [optHit_eq_true] at hu' ⊢; rwa [hπ'_other u h0 h1] at hu'
    have hstrict : optBadCount f π' < optBadCount f π :=
      list_filter_strict_mono (List.finRange r) (optHit f π') (optHit f π) hsub
        u₀ (List.mem_finRange u₀) hgood0 ((optHit_eq_true f π u₀).mpr hu₀_hit)
    have hle1 := hmax π' hπ'_bij
    have hle2 := hle_r π
    have hle3 := hle_r π'
    omega

theorem copaving_unique_dep_ext {N r : Nat} (hr1 : r ≥ 1) (hrN : r < N) (M : Matroid N r) (hcop : M.isCopaving)
    (S : Subset N) (hSind : M.isIndep S) (hScard : subCard S ≤ r - 1)
    {v₁ v₂ : Fin N} (hv1S : S v₁ = false) (hv2S : S v₂ = false)
    (hdep1 : ¬ M.isIndep (sInsert S v₁)) (hdep2 : ¬ M.isIndep (sInsert S v₂)) :
    v₁ = v₂ := by
  exact Classical.byContradiction fun hne => by
    obtain ⟨K₁, hK1_circ, hK1_sub⟩ := M.exists_circuit_sub (sInsert S v₁) hdep1
    obtain ⟨K₂, hK2_circ, hK2_sub⟩ := M.exists_circuit_sub (sInsert S v₂) hdep2
    have hK1_v1 : K₁ v₁ = true := Classical.byContradiction fun hf => by
      have hsubS : isSub K₁ S := fun x hx => by
        have h1 := hK1_sub x hx
        by_cases hxv : x = v₁
        · subst hxv; exact absurd hx hf
        · rwa [sInsert_ne S hxv] at h1
      exact hK1_circ.1 (M.isIndep_of_sub hSind hsubS)
    have hK2_v1 : K₂ v₁ = false := by
      cases h : K₂ v₁
      · rfl
      · have h1 := hK2_sub v₁ h
        rw [sInsert_ne S hne, hv1S] at h1; cases h1
    have hK_ne : K₁ ≠ K₂ := fun heq => by rw [heq] at hK1_v1; rw [hK2_v1] at hK1_v1; cases hK1_v1
    have hunion_sub : isSub (sUnion K₁ K₂) (sInsert (sInsert S v₁) v₂) := fun x hx => by
      simp only [sUnion, Bool.or_eq_true] at hx
      cases hx with
      | inl h1 =>
        by_cases hxv2 : x = v₂
        · subst hxv2; exact sInsert_self _ _
        · rw [sInsert_ne _ hxv2]; exact hK1_sub x h1
      | inr h2 =>
        by_cases hxv2 : x = v₂
        · subst hxv2; exact sInsert_self _ _
        · rw [sInsert_ne _ hxv2]
          have h2' := hK2_sub x h2
          rw [sInsert_ne S hxv2] at h2'
          by_cases hxv1 : x = v₁
          · subst hxv1; exact sInsert_self _ _
          · rw [sInsert_ne S hxv1]; exact h2'
    have hcard_le : subCard (sUnion K₁ K₂) ≤ r + 1 := by
      have h1 := subCard_mono hunion_sub
      have h2 := subCard_insert_le (sInsert S v₁) v₂
      have h3 := subCard_insert_le S v₁
      omega
    have hcard_ge := M.copaving_circuit_union_ge hrN hcop hK1_circ hK2_circ hK_ne
    omega

theorem copaving_disj_not_both_dep {N r : Nat} (hrN : r < N) (M : Matroid N r)
    (hcop : M.isCopaving) (hll : M.isLoopless)
    (S₁ S₂ : Subset N)
    (hdisj : ∀ e, S₁ e = true → S₂ e = false)
    (hsum : subCard S₁ + subCard S₂ ≤ r)
    (x : Fin N)
    (hdep1 : ¬ M.isIndep (sInsert S₁ x)) (hdep2 : ¬ M.isIndep (sInsert S₂ x)) : False := by
  obtain ⟨K₁, hK1_circ, hK1_sub⟩ := M.exists_circuit_sub (sInsert S₁ x) hdep1
  obtain ⟨K₂, hK2_circ, hK2_sub⟩ := M.exists_circuit_sub (sInsert S₂ x) hdep2
  have hK_ne : K₁ ≠ K₂ := fun heq => by
    subst heq
    have hsub_sing : isSub K₁ (sInsert (sEmpty N) x) := fun e he => by
      by_cases hex : e = x
      · subst hex; exact sInsert_self _ _
      · have h1 := hK1_sub e he; rw [sInsert_ne S₁ hex] at h1
        have h2 := hK2_sub e he; rw [sInsert_ne S₂ hex] at h2
        rw [hdisj e h1] at h2; cases h2
    obtain ⟨B, hB, hBx⟩ := hll x
    have hsing_ind : M.isIndep (sInsert (sEmpty N) x) := ⟨B, hB, fun e he => by
      by_cases hex : e = x
      · subst hex; exact hBx
      · rw [sInsert_ne _ hex] at he; simp [sEmpty] at he⟩
    exact hK1_circ.1 (M.isIndep_of_sub hsing_ind hsub_sing)
  have hunion_sub : isSub (sUnion K₁ K₂) (sInsert (sUnion S₁ S₂) x) := fun e he => by
    simp only [sUnion, Bool.or_eq_true] at he
    by_cases hex : e = x
    · subst hex; exact sInsert_self _ _
    · rw [sInsert_ne _ hex]; simp only [sUnion, Bool.or_eq_true]
      cases he with
      | inl h1 => left; have h1' := hK1_sub e h1; rwa [sInsert_ne S₁ hex] at h1'
      | inr h2 => right; have h2' := hK2_sub e h2; rwa [sInsert_ne S₂ hex] at h2'
  have hcard_u : subCard (sUnion S₁ S₂) ≤ subCard S₁ + subCard S₂ := by
    have := list_filter_union_inter (List.finRange N) S₁ S₂
    change ((List.finRange N).filter (fun x => S₁ x || S₂ x)).length ≤
      ((List.finRange N).filter S₁).length + ((List.finRange N).filter S₂).length
    omega
  have hcard_le : subCard (sUnion K₁ K₂) ≤ r + 1 := by
    have h1 := subCard_mono hunion_sub
    have h2 := subCard_insert_le (sUnion S₁ S₂) x
    omega
  have hcard_ge := M.copaving_circuit_union_ge hrN hcop hK1_circ hK2_circ hK_ne
  omega

-- ============================================================================
-- SECTION 12: GHOST-HALL DETERMINISTIC ALL-`m` COPAVING CIRCULANT (`m ≥ 2r`)
-- ============================================================================

def realCol {m r : Nat} (p : Fin m → Fin r → Fin r) (k : Nat) (j : Fin m) : Subset (m * r) :=
  fun e =>
    if hr : r > 0 then
      let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
      let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
      if i.val < k then
        if hd : cycSub i j < r then p i ⟨cycSub i j, hd⟩ == c else false
      else false
    else false

theorem realCol_rectIdx {m r : Nat} (p : Fin m → Fin r → Fin r) (k : Nat) (j i : Fin m) (c : Fin r) :
    realCol p k j (rectIdx i c) =
      if i.val < k then
        if hd : cycSub i j < r then p i ⟨cycSub i j, hd⟩ == c else false
      else false := by
  have hr : r > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r + c.val) / r = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r + c.val) % r = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [realCol, rectIdx, hr, dite_true]
  have hc : (⟨(i.val * r + c.val) % r, Nat.mod_lt _ hr⟩ : Fin r) = c := Fin.ext hmod
  simp only [hc, hdiv]

theorem realCol_zero {m r : Nat} (p : Fin m → Fin r → Fin r) (j : Fin m) :
    realCol p 0 j = sEmpty (m * r) := by
  funext e; simp [realCol, sEmpty]

theorem realCol_m {m r : Nat} (hr : r > 0) (p : Fin m → Fin r → Fin r) (j : Fin m) :
    realCol p m j = circCol p j := by
  funext e
  let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
  let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
  have he : e = rectIdx i c := rectIdx_decomp hr e
  rw [he, realCol_rectIdx, circCol_rectIdx]
  simp only [i.isLt, ↓reduceIte]

def cycSubCol {m : Nat} (hm : m > 0) (i : Fin m) (d : Nat) : Fin m :=
  ⟨(i.val + m - d % m) % m, Nat.mod_lt _ hm⟩

theorem cycSub_cycSubCol {m : Nat} (hm : m > 0) (i : Fin m) (d : Nat) (hd : d < m) :
    cycSub i (cycSubCol hm i d) = d := by
  have hi := i.isLt
  have hdm : d % m = d := Nat.mod_eq_of_lt hd
  have h1 : cycAdd hm (cycSubCol hm i d) d = i := by
    apply Fin.ext
    show (((i.val + m - d % m) % m) + d) % m = i.val
    rw [hdm, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hsum : i.val + m - d + d = i.val + m := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  exact (cycAdd_eq_iff hm (cycSubCol hm i d) i d hd).mp h1

theorem cycSubCol_eq_iff {m : Nat} (hm : m > 0) (i j : Fin m) (d : Nat) (hd : d < m) :
    cycSubCol hm i d = j ↔ cycSub i j = d := by
  constructor
  · intro h; rw [← h, cycSub_cycSubCol hm i d hd]
  · intro h; exact cycSub_inj_right hm ((cycSub_cycSubCol hm i d hd).trans h.symm)

theorem subCard_realCol {m r : Nat} (hr : r > 0) (p : Fin m → Fin r → Fin r) (k : Nat) (j : Fin m) :
    subCard (realCol p k j) =
      ((List.finRange m).filter (fun i => decide (i.val < k ∧ cycSub i j < r))).length := by
  let l := (List.finRange (m * r)).filter (realCol p k j)
  let rows := (List.finRange m).filter (fun i => decide (i.val < k ∧ cycSub i j < r))
  let f : Fin m → Fin (m * r) := fun i =>
    if hd : cycSub i j < r then rectIdx i (p i ⟨cycSub i j, hd⟩) else rectIdx i ⟨0, hr⟩
  let img := rows.map f
  have hnd_l : l.Nodup := (List.nodup_finRange _).filter _
  have hnd_rows : rows.Nodup := (List.nodup_finRange _).filter _
  have hnd_img : img.Nodup := nodup_map_of_inj hnd_rows (fun a ha b hb hab => by
    have ha' := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' := of_decide_eq_true (List.mem_filter.mp hb).2
    dsimp only [f] at hab
    simp only [ha'.2, hb'.2, dite_true] at hab
    exact (rectIdx_inj hab).1)
  have hsub1 : ∀ x ∈ l, x ∈ img := by
    intro x hx
    have hrc := (List.mem_filter.mp hx).2
    let i : Fin m := ⟨x.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ x.isLt)⟩
    let c : Fin r := ⟨x.val % r, Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx i c := rectIdx_decomp hr x
    rw [hx_eq, realCol_rectIdx] at hrc
    split at hrc
    · rename_i hik
      split at hrc
      · rename_i hd
        have hpc : p i ⟨cycSub i j, hd⟩ = c := (beq_fin_eq _ _).mp hrc
        refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true ⟨hik, hd⟩⟩, ?_⟩
        dsimp only [f]; simp only [hd, dite_true, hpc, ← hx_eq]
      · cases hrc
    · cases hrc
  have hsub2 : ∀ x ∈ img, x ∈ l := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' := of_decide_eq_true (List.mem_filter.mp hi).2
    refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
    dsimp only [f]; simp only [hi'.2, dite_true]
    rw [realCol_rectIdx]; simp only [hi'.1, hi'.2, ↓reduceIte, dite_true, BEq.rfl]
  have hle1 := nodup_length_le_of_subset l img hnd_l hsub1
  have hle2 := nodup_length_le_of_subset img l hnd_img hsub2
  have hlen : img.length = rows.length := List.length_map ..
  show l.length = rows.length
  omega

theorem realCol_step_hit {m r : Nat} (hr : r > 0) {k : Nat} (hk : k < m)
    (p p' : Fin m → Fin r → Fin r)
    (hprev : ∀ i : Fin m, i.val < k → p' i = p i)
    (j : Fin m) (hd : cycSub ⟨k, hk⟩ j < r) :
    realCol p' (k + 1) j = sInsert (realCol p k j) (rectIdx ⟨k, hk⟩ (p' ⟨k, hk⟩ ⟨cycSub ⟨k, hk⟩ j, hd⟩)) := by
  funext e
  let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
  let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
  have he : e = rectIdx i c := rectIdx_decomp hr e
  rw [he, realCol_rectIdx]
  by_cases hik : i.val < k
  · have hik1 : i.val < k + 1 := by omega
    have hne : rectIdx i c ≠ rectIdx ⟨k, hk⟩ (p' ⟨k, hk⟩ ⟨cycSub ⟨k, hk⟩ j, hd⟩) := fun h => by
      have hv : i.val = k := congrArg Fin.val (rectIdx_inj h).1
      omega
    rw [sInsert_ne _ hne, realCol_rectIdx]
    simp only [hik, hik1, ↓reduceIte, hprev i hik]
  · by_cases hiek : i.val = k
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hiek
      rw [hi_eq]
      have hik1 : k < k + 1 := by omega
      simp only [hik1, ↓reduceIte, hd, dite_true]
      by_cases hc : p' ⟨k, hk⟩ ⟨cycSub ⟨k, hk⟩ j, hd⟩ = c
      · rw [hc, sInsert_self]; simp
      · have hne : rectIdx ⟨k, hk⟩ c ≠ rectIdx ⟨k, hk⟩ (p' ⟨k, hk⟩ ⟨cycSub ⟨k, hk⟩ j, hd⟩) := fun h =>
          hc (rectIdx_inj h).2.symm
        rw [sInsert_ne _ hne, realCol_rectIdx, beq_fin_false_of_ne hc]
        have hnotk : ¬ (k < k) := Nat.lt_irrefl k
        simp only [hnotk, ↓reduceIte]
    · have hnot1 : ¬ (i.val < k + 1) := by omega
      have hne : rectIdx i c ≠ rectIdx ⟨k, hk⟩ (p' ⟨k, hk⟩ ⟨cycSub ⟨k, hk⟩ j, hd⟩) := fun h =>
        hiek (congrArg Fin.val (rectIdx_inj h).1)
      rw [sInsert_ne _ hne, realCol_rectIdx]
      simp only [hik, hnot1, ↓reduceIte]

theorem realCol_step_miss {m r : Nat} (hr : r > 0) {k : Nat} (hk : k < m)
    (p p' : Fin m → Fin r → Fin r)
    (hprev : ∀ i : Fin m, i.val < k → p' i = p i)
    (j : Fin m) (hnd : ¬ (cycSub ⟨k, hk⟩ j < r)) :
    realCol p' (k + 1) j = realCol p k j := by
  funext e
  let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
  let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hr⟩
  have he : e = rectIdx i c := rectIdx_decomp hr e
  rw [he, realCol_rectIdx, realCol_rectIdx]
  by_cases hik : i.val < k
  · have hik1 : i.val < k + 1 := by omega
    simp only [hik, hik1, ↓reduceIte, hprev i hik]
  · by_cases hiek : i.val = k
    · have hi_eq : i = ⟨k, hk⟩ := Fin.ext hiek
      rw [hi_eq]
      have hnotk : ¬ (k < k) := Nat.lt_irrefl k
      simp only [hnotk, Nat.lt_succ_self, ↓reduceIte, hnd, dite_false]
    · have hnot1 : ¬ (i.val < k + 1) := by omega
      simp only [hik, hnot1, ↓reduceIte]

theorem sInsert_comm {N : Nat} (S : Subset N) (a b : Fin N) :
    sInsert (sInsert S a) b = sInsert (sInsert S b) a := by
  funext e
  by_cases heb : e = b
  · rw [heb]
    by_cases hba : b = a
    · rw [hba, sInsert_self]
    · rw [sInsert_self, sInsert_ne _ hba, sInsert_self]
  · rw [sInsert_ne _ heb]
    by_cases hea : e = a
    · rw [hea, sInsert_self, sInsert_self]
    · rw [sInsert_ne _ hea, sInsert_ne _ hea, sInsert_ne _ heb]

def ghostRow (m r : Nat) (hrm : r ≤ m) (t : Fin (r - 1)) : Fin m :=
  ⟨m - r + 1 + t.val, by have := t.isLt; omega⟩

def ghostCol (m r : Nat) (hm : 2 * r ≤ m) (t : Fin (r - 1)) : Fin m :=
  ⟨m - 2 * r + 2 + t.val, by have := t.isLt; omega⟩

def activeCol {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    (k : Nat) (j : Fin m) : Subset (m * r) :=
  let base := realCol p k j
  if hj1 : m - 2 * r + 2 ≤ j.val then
    if hj2 : j.val ≤ m - r then
      let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
      if t.val + 1 ≤ k ∧ k ≤ (ghostRow m r (by omega) t).val then
        match gmap t with
        | none => base
        | some v => sInsert base (rectIdx (ghostRow m r (by omega) t) v)
      else base
    else base
  else base

def preCol {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    (k : Nat) (j : Fin m) : Subset (m * r) :=
  let base := realCol p k j
  if hj1 : m - 2 * r + 2 ≤ j.val then
    if hj2 : j.val ≤ m - r then
      let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
      if t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val then
        match gmap t with
        | none => base
        | some v => sInsert base (rectIdx (ghostRow m r (by omega) t) v)
      else base
    else base
  else base

theorem preCol_sub_activeCol {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    (k : Nat) (j : Fin m) :
    isSub (preCol hr hm p gmap k j) (activeCol hr hm p gmap k j) := by
  intro e he
  dsimp only [preCol, activeCol] at he ⊢
  by_cases hj1 : m - 2 * r + 2 ≤ j.val
  · simp only [hj1, dite_true] at he ⊢
    by_cases hj2 : j.val ≤ m - r
    · simp only [hj2, dite_true] at he ⊢
      let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
      by_cases hlt : t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val
      · have hle : t.val + 1 ≤ k ∧ k ≤ (ghostRow m r (by omega) t).val := ⟨hlt.1, Nat.le_of_lt hlt.2⟩
        rw [ite_pos hlt] at he; rw [ite_pos hle]; exact he
      · rw [ite_neg hlt] at he
        by_cases hle : t.val + 1 ≤ k ∧ k ≤ (ghostRow m r (by omega) t).val
        · rw [ite_pos hle]
          cases gmap t with
          | none => exact he
          | some v =>
            dsimp only
            by_cases hex : e = rectIdx (ghostRow m r (by omega) t) v
            · rw [hex, sInsert_self]
            · rw [sInsert_ne _ hex]; exact he
        · rw [ite_neg hle]; exact he
    · simp only [hj2, dite_false] at he ⊢; exact he
  · simp only [hj1, dite_false] at he ⊢; exact he

theorem activeCol_of_not_ghost {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    (k : Nat) (j : Fin m)
    (h : ¬ (m - 2 * r + 2 ≤ j.val ∧ j.val ≤ m - r ∧
            (j.val - (m - 2 * r + 2)) + 1 ≤ k ∧ k ≤ m - r + 1 + (j.val - (m - 2 * r + 2)))) :
    activeCol hr hm p gmap k j = realCol p k j := by
  dsimp only [activeCol]
  by_cases hj1 : m - 2 * r + 2 ≤ j.val
  · simp only [hj1, dite_true]
    by_cases hj2 : j.val ≤ m - r
    · simp only [hj2, dite_true]
      have hnot : ¬ ((j.val - (m - 2 * r + 2)) + 1 ≤ k ∧ k ≤ m - r + 1 + (j.val - (m - 2 * r + 2))) :=
        fun h' => h ⟨hj1, hj2, h'⟩
      exact ite_neg hnot
    · simp only [hj2, dite_false]
  · simp only [hj1, dite_false]

theorem preCol_of_not_ghost {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    (k : Nat) (j : Fin m)
    (h : ¬ (m - 2 * r + 2 ≤ j.val ∧ j.val ≤ m - r ∧
            (j.val - (m - 2 * r + 2)) + 1 ≤ k ∧ k < m - r + 1 + (j.val - (m - 2 * r + 2)))) :
    preCol hr hm p gmap k j = realCol p k j := by
  dsimp only [preCol]
  by_cases hj1 : m - 2 * r + 2 ≤ j.val
  · simp only [hj1, dite_true]
    by_cases hj2 : j.val ≤ m - r
    · simp only [hj2, dite_true]
      have hnot : ¬ ((j.val - (m - 2 * r + 2)) + 1 ≤ k ∧ k < m - r + 1 + (j.val - (m - 2 * r + 2))) :=
        fun h' => h ⟨hj1, hj2, h'⟩
      exact ite_neg hnot
    · simp only [hj2, dite_false]
  · simp only [hj1, dite_false]

theorem activeCol_ghostCol {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    (k : Nat) (t : Fin (r - 1)) :
    activeCol hr hm p gmap k (ghostCol m r hm t) =
      if t.val + 1 ≤ k ∧ k ≤ (ghostRow m r (by omega) t).val then
        match gmap t with
        | none => realCol p k (ghostCol m r hm t)
        | some v => sInsert (realCol p k (ghostCol m r hm t)) (rectIdx (ghostRow m r (by omega) t) v)
      else realCol p k (ghostCol m r hm t) := by
  have ht := t.isLt
  have hj1 : m - 2 * r + 2 ≤ (ghostCol m r hm t).val := by simp [ghostCol]
  have hj2 : (ghostCol m r hm t).val ≤ m - r := by simp [ghostCol]; omega
  have hval : (ghostCol m r hm t).val - (m - 2 * r + 2) = t.val := by simp [ghostCol]
  dsimp only [activeCol]
  simp only [hj1, hj2, dite_true, hval]

theorem preCol_ghostCol {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    (k : Nat) (t : Fin (r - 1)) :
    preCol hr hm p gmap k (ghostCol m r hm t) =
      if t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val then
        match gmap t with
        | none => realCol p k (ghostCol m r hm t)
        | some v => sInsert (realCol p k (ghostCol m r hm t)) (rectIdx (ghostRow m r (by omega) t) v)
      else realCol p k (ghostCol m r hm t) := by
  have ht := t.isLt
  have hj1 : m - 2 * r + 2 ≤ (ghostCol m r hm t).val := by simp [ghostCol]
  have hj2 : (ghostCol m r hm t).val ≤ m - r := by simp [ghostCol]; omega
  have hval : (ghostCol m r hm t).val - (m - 2 * r + 2) = t.val := by simp [ghostCol]
  dsimp only [preCol]
  simp only [hj1, hj2, dite_true, hval]

theorem preCol_row_k_false {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    {k : Nat} (hk : k < m) (j : Fin m) (v : Fin r) :
    preCol hr hm p gmap k j (rectIdx ⟨k, hk⟩ v) = false := by
  have hreal : realCol p k j (rectIdx ⟨k, hk⟩ v) = false := by
    rw [realCol_rectIdx]; simp
  dsimp only [preCol]
  by_cases hj1 : m - 2 * r + 2 ≤ j.val
  · simp only [hj1, dite_true]
    by_cases hj2 : j.val ≤ m - r
    · simp only [hj2, dite_true]
      let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
      by_cases hact : t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val
      · rw [ite_pos hact]
        cases gmap t with
        | none => exact hreal
        | some w =>
          dsimp only
          have hne : rectIdx ⟨k, hk⟩ v ≠ rectIdx (ghostRow m r (by omega) t) w := fun h => by
            have hv := congrArg Fin.val (rectIdx_inj h).1
            exact absurd hv (Nat.ne_of_lt hact.2)
          rw [sInsert_ne _ hne]; exact hreal
      · rw [ite_neg hact]; exact hreal
    · simp only [hj2, dite_false]; exact hreal
  · simp only [hj1, dite_false]; exact hreal

theorem subCard_preCol_le_rm1 {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r))
    {k : Nat} (hk : k < m) (j : Fin m) (hd : cycSub ⟨k, hk⟩ j < r) :
    subCard (preCol hr hm p gmap k j) ≤ r - 1 := by
  have hmpos : m > 0 := by omega
  have hrpos : r > 0 := by omega
  have hfull_len : ((List.finRange m).filter (fun i => decide (cycSub i j < r))).length = r := by
    let l1 := (List.finRange m).filter (fun i => decide (cycSub i j < r))
    let l2 := (List.finRange r).map (fun t : Fin r => cycAdd hmpos j t.val)
    have hnd1 : l1.Nodup := (List.nodup_finRange _).filter _
    have hnd2 : l2.Nodup := nodup_map_of_inj (List.nodup_finRange r) (fun a _ b _ hab => by
      have ha := cycSub_cycAdd hmpos j a.val (by omega)
      have hb := cycSub_cycAdd hmpos j b.val (by omega)
      rw [hab] at ha; exact Fin.ext (ha.symm.trans hb))
    have hs1 : ∀ x ∈ l1, x ∈ l2 := fun x hx => by
      have hlt := of_decide_eq_true (List.mem_filter.mp hx).2
      refine List.mem_map.mpr ⟨⟨cycSub x j, hlt⟩, List.mem_finRange _, cycAdd_cycSub hmpos x j⟩
    have hs2 : ∀ x ∈ l2, x ∈ l1 := fun x hx => by
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ?_⟩
      rw [cycSub_cycAdd hmpos j t.val (by omega)]; exact t.isLt
    have hle1 := nodup_length_le_of_subset l1 l2 hnd1 hs1
    have hle2 := nodup_length_le_of_subset l2 l1 hnd2 hs2
    have hlen2 : l2.length = r := by simp [l2]
    show l1.length = r
    omega
  by_cases hact : m - 2 * r + 2 ≤ j.val ∧ j.val ≤ m - r ∧
      (j.val - (m - 2 * r + 2)) + 1 ≤ k ∧ k < m - r + 1 + (j.val - (m - 2 * r + 2))
  · let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
    let i_k : Fin m := ⟨k, hk⟩
    let i_l : Fin m := ghostRow m r (by omega) t
    have hil_lt : cycSub i_l j < r := by
      simp only [cycSub, i_l, ghostRow, t]
      have hval : m - r + 1 + (j.val - (m - 2 * r + 2)) + m - j.val = (r - 1) + m := by omega
      rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    have hne_kl : i_k ≠ i_l := fun h => by
      have := congrArg Fin.val h; simp [i_k, i_l, ghostRow, t] at this; omega
    let p_real : Fin m → Bool := fun i => decide (i.val < k ∧ cycSub i j < r)
    let p_mid : Fin m → Bool := fun i => decide ((i.val < k ∨ i = i_k) ∧ cycSub i j < r)
    let p_full : Fin m → Bool := fun i => decide (cycSub i j < r)
    have hlt1 : ((List.finRange m).filter p_real).length < ((List.finRange m).filter p_mid).length :=
      list_filter_strict_mono (List.finRange m) p_real p_mid
        (fun i _ hi => by
          have h' := of_decide_eq_true hi
          exact decide_eq_true ⟨Or.inl h'.1, h'.2⟩)
        i_k (List.mem_finRange i_k)
        (by simp [p_real, i_k])
        (decide_eq_true ⟨Or.inr rfl, hd⟩)
    have hlt2 : ((List.finRange m).filter p_mid).length < ((List.finRange m).filter p_full).length :=
      list_filter_strict_mono (List.finRange m) p_mid p_full
        (fun i _ hi => decide_eq_true (of_decide_eq_true hi).2)
        i_l (List.mem_finRange i_l)
        (by
          have hnot1 : ¬ (i_l.val < k) := by simp [i_l, ghostRow, t]; omega
          have hnot2 : i_l ≠ i_k := Ne.symm hne_kl
          simp [p_mid, hnot1, hnot2])
        (decide_eq_true hil_lt)
    have hfull_eq : ((List.finRange m).filter p_full).length = r := hfull_len
    have hreal_le : subCard (realCol p k j) ≤ r - 2 := by
      rw [subCard_realCol hrpos p k j]
      change ((List.finRange m).filter p_real).length ≤ r - 2
      omega
    have hact_le : subCard (preCol hr hm p gmap k j) ≤ subCard (realCol p k j) + 1 := by
      dsimp only [preCol]
      simp only [hact.1, hact.2.1, dite_true]
      have hcond : t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val := ⟨hact.2.2.1, hact.2.2.2⟩
      rw [ite_pos hcond]
      cases gmap t with
      | none => dsimp only; omega
      | some v => exact subCard_insert_le _ _
    omega
  · rw [preCol_of_not_ghost hr hm p gmap k j hact, subCard_realCol hrpos p k j]
    let p_real : Fin m → Bool := fun i => decide (i.val < k ∧ cycSub i j < r)
    let p_full : Fin m → Bool := fun i => decide (cycSub i j < r)
    have hlt := list_filter_strict_mono (List.finRange m) p_real p_full
      (fun i _ hi => decide_eq_true (of_decide_eq_true hi).2)
      ⟨k, hk⟩ (List.mem_finRange _)
      (by simp [p_real])
      (decide_eq_true hd)
    have hfull_eq : ((List.finRange m).filter p_full).length = r := hfull_len
    change ((List.finRange m).filter p_real).length ≤ r - 1
    omega

theorem preCol_disjoint {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (p : Fin m → Fin r → Fin r) (hp : ∀ i : Fin m, i.val < k → IsBijective (p i))
    (gmap : Fin (r - 1) → Option (Fin r))
    {j₁ j₂ : Fin m} (hne : j₁ ≠ j₂) (e : Fin (m * r))
    (h1 : preCol hr hm p gmap k j₁ e = true) :
    preCol hr hm p gmap k j₂ e = false := by
  have hmpos : m > 0 := by omega
  have hrpos : r > 0 := by omega
  let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
  let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hrpos⟩
  have he : e = rectIdx i c := rectIdx_decomp hrpos e
  rw [he] at h1 ⊢
  have classify : ∀ j : Fin m, preCol hr hm p gmap k j (rectIdx i c) = true →
      (i.val < k ∧ ∃ hd : cycSub i j < r, p i ⟨cycSub i j, hd⟩ = c) ∨
      (∃ t : Fin (r - 1), j = ghostCol m r hm t ∧ t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val ∧
        i = ghostRow m r (by omega) t ∧ gmap t = some c) := by
    intro j hj
    by_cases hact : m - 2 * r + 2 ≤ j.val ∧ j.val ≤ m - r ∧
        (j.val - (m - 2 * r + 2)) + 1 ≤ k ∧ k < m - r + 1 + (j.val - (m - 2 * r + 2))
    · let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
      have hj_eq : j = ghostCol m r hm t := Fin.ext (by simp [ghostCol, t]; omega)
      rw [hj_eq, preCol_ghostCol] at hj
      have hcond : t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val := ⟨hact.2.2.1, hact.2.2.2⟩
      rw [ite_pos hcond] at hj
      have heq_f : ∀ (j' : Fin m) (h : j = j') (hd : cycSub i j' < r),
          (p i ⟨cycSub i j', hd⟩ == c) = true → ∃ hd' : cycSub i j < r, p i ⟨cycSub i j, hd'⟩ = c := by
        intro j' h hd hp'; rw [h]; exact ⟨hd, (beq_fin_eq _ _).mp hp'⟩
      cases hg : gmap t with
      | none =>
        rw [hg] at hj; dsimp only at hj
        rw [realCol_rectIdx] at hj
        split at hj
        · rename_i hik; split at hj
          · rename_i hd; left; exact ⟨hik, heq_f _ hj_eq hd hj⟩
          · cases hj
        · cases hj
      | some w =>
        rw [hg] at hj; dsimp only at hj
        by_cases heq : rectIdx i c = rectIdx (ghostRow m r (by omega) t) w
        · have ⟨hir, hic⟩ := rectIdx_inj heq
          right; exact ⟨t, hj_eq, hcond.1, hcond.2, hir, by rw [hic]; exact hg⟩
        · rw [sInsert_ne _ heq, realCol_rectIdx] at hj
          split at hj
          · rename_i hik; split at hj
            · rename_i hd; left; exact ⟨hik, heq_f _ hj_eq hd hj⟩
            · cases hj
          · cases hj
    · rw [preCol_of_not_ghost hr hm p gmap k j hact, realCol_rectIdx] at hj
      split at hj
      · rename_i hik; split at hj
        · rename_i hd; left; exact ⟨hik, hd, (beq_fin_eq _ _).mp hj⟩
        · cases hj
      · cases hj
  cases h2 : preCol hr hm p gmap k j₂ (rectIdx i c)
  · rfl
  · exfalso
    cases classify j₁ h1 with
    | inl r1 =>
      cases classify j₂ h2 with
      | inl r2 =>
        obtain ⟨hik, hd1, hp1⟩ := r1
        obtain ⟨_, hd2, hp2⟩ := r2
        have hslot := (hp i hik).1 ⟨cycSub i j₁, hd1⟩ ⟨cycSub i j₂, hd2⟩ (hp1.trans hp2.symm)
        exact hne (cycSub_inj_right hmpos (congrArg Fin.val hslot))
      | inr g2 =>
        obtain ⟨_, _, _, hk_lt, hi_eq, _⟩ := g2
        rw [hi_eq] at r1; omega
    | inr g1 =>
      cases classify j₂ h2 with
      | inl r2 =>
        obtain ⟨_, _, _, hk_lt, hi_eq, _⟩ := g1
        rw [hi_eq] at r2; omega
      | inr g2 =>
        obtain ⟨t1, hj1_eq, _, _, hi1, _⟩ := g1
        obtain ⟨t2, hj2_eq, _, _, hi2, _⟩ := g2
        have ht_eq : t1 = t2 := Fin.ext (by
          have hv := congrArg Fin.val (hi1.symm.trans hi2)
          simp [ghostRow] at hv; omega)
        subst ht_eq
        exact hne (hj1_eq.trans hj2_eq.symm)

def GhostInv {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m) (M : Matroid (m * r) r)
    (k : Nat) (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r)) : Prop :=
  (∀ i : Fin m, i.val < k → IsBijective (p i)) ∧
  (∀ j : Fin m, M.isIndep (activeCol hr hm p gmap k j)) ∧
  (∀ t : Fin (r - 1), t.val + 1 ≤ k → k ≤ (ghostRow m r (by omega) t).val →
    ∀ v : Fin r, ¬ M.isIndep (sInsert (realCol p k (ghostRow m r (by omega) t)) (rectIdx (ghostRow m r (by omega) t) v)) →
      gmap t = some v)

theorem rota_copaving_circulant_ge_2r {m r : Nat} (hr : r ≥ 3) (hm : 2 * r ≤ m)
    (M : Matroid (m * r) r) (hcop : M.isCopaving) (hll : M.isLoopless) :
    ∃ p : Fin m → Fin r → Fin r,
      (∀ i, IsBijective (p i)) ∧
      (∀ j, M.isBasis (circCol p j)) := by
  have hmpos : m > 0 := by omega
  have hrpos : r > 0 := by omega
  have hrN : r < m * r := by
    calc r = 1 * r := (Nat.one_mul r).symm
      _ < m * r := Nat.mul_lt_mul_of_pos_right (by omega) hrpos
  suffices hstep : ∀ k : Nat, k ≤ m →
      ∃ (p : Fin m → Fin r → Fin r) (gmap : Fin (r - 1) → Option (Fin r)),
        GhostInv hr hm M k p gmap by
    obtain ⟨p, gmap, hbij, hind, _⟩ := hstep m (Nat.le_refl m)
    refine ⟨p, fun i => hbij i i.isLt, fun j => ?_⟩
    have hj_not : ¬ (m - 2 * r + 2 ≤ j.val ∧ j.val ≤ m - r ∧
        (j.val - (m - 2 * r + 2)) + 1 ≤ m ∧ m ≤ m - r + 1 + (j.val - (m - 2 * r + 2))) := by omega
    have hact_eq : activeCol hr hm p gmap m j = circCol p j := by
      rw [activeCol_of_not_ghost hr hm p gmap m j hj_not, realCol_m hrpos]
    have hj_ind : M.isIndep (circCol p j) := hact_eq ▸ hind j
    exact M.isBasis_of_isIndep_card hj_ind (subCard_circCol hrpos (by omega) p j)
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => id, fun _ => none, fun i hi => by omega, fun j => ?_, fun t ht => by omega⟩
    have hnot : ¬ (m - 2 * r + 2 ≤ j.val ∧ j.val ≤ m - r ∧
        (j.val - (m - 2 * r + 2)) + 1 ≤ 0 ∧ 0 ≤ m - r + 1 + (j.val - (m - 2 * r + 2))) := by omega
    rw [activeCol_of_not_ghost hr hm _ _ 0 j hnot, realCol_zero]
    obtain ⟨B, hB⟩ := M.nonempty
    exact ⟨B, hB, fun e he => by simp [sEmpty] at he⟩
  | succ k ih =>
    intro hkm
    have hk : k < m := by omega
    obtain ⟨p, gmap, hbij_prev, hind_prev, hghost_prev⟩ := ih (by omega)
    let ik : Fin m := ⟨k, hk⟩
    let colOf : Fin r → Fin m := fun d => cycSubCol hmpos ik d.val
    have hcolOf_sub : ∀ d : Fin r, cycSub ik (colOf d) = d.val := fun d =>
      cycSub_cycSubCol hmpos ik d.val (by omega)
    have hpre_ind : ∀ j : Fin m, M.isIndep (preCol hr hm p gmap k j) := fun j =>
      M.isIndep_of_sub (hind_prev j) (preCol_sub_activeCol hr hm p gmap k j)
    let forb : Fin r → Option (Fin r) := fun d =>
      @dite _ (∃ v : Fin r, ¬ M.isIndep (sInsert (preCol hr hm p gmap k (colOf d)) (rectIdx ik v)))
        (Classical.propDecidable _)
        (fun h => some (Classical.choose h))
        (fun _ => none)
    have hforb_spec : ∀ d v, forb d ≠ some v →
        M.isIndep (sInsert (preCol hr hm p gmap k (colOf d)) (rectIdx ik v)) := by
      intro d v hne
      exact Classical.byContradiction fun hdep => by
        have hex : ∃ w : Fin r, ¬ M.isIndep (sInsert (preCol hr hm p gmap k (colOf d)) (rectIdx ik w)) := ⟨v, hdep⟩
        have hfd : forb d = some (Classical.choose hex) := @dite_pos _ _ (Classical.propDecidable _) _ _ hex
        have hchoose := Classical.choose_spec hex
        have hcard := subCard_preCol_le_rm1 hr hm p gmap hk (colOf d) (by rw [hcolOf_sub d]; exact d.isLt)
        have hv_eq := copaving_unique_dep_ext (by omega) hrN M hcop (preCol hr hm p gmap k (colOf d))
          (hpre_ind (colOf d)) hcard
          (preCol_row_k_false hr hm p gmap hk (colOf d) (Classical.choose hex))
          (preCol_row_k_false hr hm p gmap hk (colOf d) v)
          hchoose hdep
        have hval_eq : Classical.choose hex = v := (rectIdx_inj hv_eq).2
        rw [hval_eq] at hfd
        exact hne hfd
    have hnot_all : ¬ ∃ v : Fin r, ∀ d : Fin r, forb d = some v := by
      rintro ⟨vstar, hvstar⟩
      have hdep_all : ∀ d : Fin r, ¬ M.isIndep (sInsert (preCol hr hm p gmap k (colOf d)) (rectIdx ik vstar)) := by
        intro d
        have hd_eq := hvstar d
        dsimp only [forb] at hd_eq
        split at hd_eq
        · rename_i hex
          have heq := Option.some.inj hd_eq
          rw [← heq]; exact Classical.choose_spec hex
        · cases hd_eq
      by_cases hk_late : m - r + 1 ≤ k
      · let t : Fin (r - 1) := ⟨k - (m - r + 1), by omega⟩
        have hik_eq : ik = ghostRow m r (by omega) t := Fin.ext (by simp [ik, ghostRow, t]; omega)
        have hcol0 : colOf ⟨0, hrpos⟩ = ghostRow m r (by omega) t := by
          rw [← hik_eq]; apply (cycSubCol_eq_iff hmpos ik ik 0 (by omega)).mpr
          simp [cycSub]
        have hcolR : colOf ⟨r - 1, by omega⟩ = ghostCol m r hm t := by
          apply (cycSubCol_eq_iff hmpos ik (ghostCol m r hm t) (r - 1) (by omega)).mpr
          simp only [cycSub, ik, ghostCol, t]
          have hval : k + m - (m - 2 * r + 2 + (k - (m - r + 1))) = (r - 1) + m := by omega
          rw [hval, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hpre_l : preCol hr hm p gmap k (ghostRow m r (by omega) t) = realCol p k (ghostRow m r (by omega) t) := by
          apply preCol_of_not_ghost hr hm p gmap k (ghostRow m r (by omega) t)
          simp [ghostRow]; omega
        have hdep_l : ¬ M.isIndep (sInsert (realCol p k (ghostRow m r (by omega) t)) (rectIdx (ghostRow m r (by omega) t) vstar)) := by
          have h0 := hdep_all ⟨0, hrpos⟩
          rwa [hcol0, hpre_l, hik_eq] at h0
        have hg_eq : gmap t = some vstar := hghost_prev t (by simp [t]; omega) (by simp [ghostRow, t]; omega) vstar hdep_l
        have hact_g : activeCol hr hm p gmap k (ghostCol m r hm t) =
            sInsert (realCol p k (ghostCol m r hm t)) (rectIdx (ghostRow m r (by omega) t) vstar) := by
          rw [activeCol_ghostCol]
          have hcond : t.val + 1 ≤ k ∧ k ≤ (ghostRow m r (by omega) t).val := by simp [ghostRow, t]; omega
          rw [ite_pos hcond, hg_eq]
        have hpre_g : preCol hr hm p gmap k (ghostCol m r hm t) = realCol p k (ghostCol m r hm t) := by
          rw [preCol_ghostCol]
          have hnot : ¬ (t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val) := by simp [ghostRow, t]; omega
          exact ite_neg hnot
        have hind_g : M.isIndep (sInsert (preCol hr hm p gmap k (colOf ⟨r - 1, by omega⟩)) (rectIdx ik vstar)) := by
          rw [hcolR, hpre_g, hik_eq, ← hact_g]
          exact hind_prev (ghostCol m r hm t)
        exact hdep_all ⟨r - 1, by omega⟩ hind_g
      · by_cases hk_small : k < 2
        · have hcol0 : colOf ⟨0, hrpos⟩ = ik := by
            apply (cycSubCol_eq_iff hmpos ik ik 0 (by omega)).mpr; simp [cycSub]
          have hpre_empty : preCol hr hm p gmap k ik = sEmpty (m * r) := by
            rw [preCol_of_not_ghost hr hm p gmap k ik (by simp [ik]; omega)]
            funext e
            let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
            let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hrpos⟩
            have he : e = rectIdx i c := rectIdx_decomp hrpos e
            rw [he, realCol_rectIdx]
            by_cases hik' : i.val < k
            · have hge : ¬ (cycSub i ik < r) := by
                simp only [cycSub, ik]
                have hval : i.val + m - k < m := by omega
                rw [Nat.mod_eq_of_lt hval]; omega
              simp [hik', hge, sEmpty]
            · simp [hik', sEmpty]
          obtain ⟨B, hB, hBx⟩ := hll (rectIdx ik vstar)
          have hind0 : M.isIndep (sInsert (preCol hr hm p gmap k (colOf ⟨0, hrpos⟩)) (rectIdx ik vstar)) := by
            rw [hcol0, hpre_empty]
            refine ⟨B, hB, fun e he => ?_⟩
            by_cases hx : e = rectIdx ik vstar
            · subst hx; exact hBx
            · rw [sInsert_ne _ hx] at he; simp [sEmpty] at he
          exact hdep_all ⟨0, hrpos⟩ hind0
        · let j0 := colOf ⟨0, hrpos⟩
          let j1 := colOf ⟨1, by omega⟩
          have hj0_eq : j0 = ik := (cycSubCol_eq_iff hmpos ik ik 0 (by omega)).mpr (by simp [cycSub])
          have hj1_val : j1.val = k - 1 := by
            have h1 := hcolOf_sub ⟨1, by omega⟩
            simp only [cycSub, ik] at h1
            have hj1lt := j1.isLt
            by_cases hle : j1.val ≤ k
            · have hsum : k + m - j1.val = (k - j1.val) + m := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
            · rw [Nat.mod_eq_of_lt (by omega)] at h1; omega
          have hj01_ne : j0 ≠ j1 := fun h => by
            have hv := congrArg Fin.val h; rw [hj0_eq] at hv; simp [ik] at hv; omega
          have hreal0_card : subCard (realCol p k j0) = 0 := by
            rw [subCard_realCol hrpos p k j0, List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro i _ hdec
            have h' := of_decide_eq_true hdec
            have hcyc := h'.2
            rw [hj0_eq] at hcyc
            simp only [cycSub, ik] at hcyc
            rw [Nat.mod_eq_of_lt (by omega)] at hcyc
            omega
          have hreal1_card : subCard (realCol p k j1) ≤ 1 := by
            rw [subCard_realCol hrpos p k j1]
            let l := (List.finRange m).filter (fun i => decide (i.val < k ∧ cycSub i j1 < r))
            have hsub_sing : ∀ i ∈ l, i ∈ [j1] := fun i hi => by
              have h' := of_decide_eq_true (List.mem_filter.mp hi).2
              have hcyc := h'.2
              simp only [cycSub] at hcyc
              by_cases hilt : i.val < j1.val
              · rw [Nat.mod_eq_of_lt (by omega)] at hcyc; omega
              · have hieq : i = j1 := Fin.ext (by omega)
                simp [hieq]
            have hle := nodup_length_le_of_subset l [j1] ((List.nodup_finRange _).filter _) hsub_sing
            exact hle
          have hpre_le_real_add1 : ∀ j : Fin m, subCard (preCol hr hm p gmap k j) ≤ subCard (realCol p k j) + 1 := fun j => by
            dsimp only [preCol]
            split
            · split
              · split
                · cases gmap _ with
                  | none => dsimp only; omega
                  | some v => exact subCard_insert_le _ _
                · omega
              · omega
            · omega
          have hcard0 : subCard (preCol hr hm p gmap k j0) ≤ 1 := by have := hpre_le_real_add1 j0; omega
          have hcard1 : subCard (preCol hr hm p gmap k j1) ≤ 2 := by have := hpre_le_real_add1 j1; omega
          exact copaving_disj_not_both_dep hrN M hcop hll
            (preCol hr hm p gmap k j0) (preCol hr hm p gmap k j1)
            (preCol_disjoint hr hm p hbij_prev gmap hj01_ne)
            (by omega)
            (rectIdx ik vstar)
            (hdep_all ⟨0, hrpos⟩)
            (hdep_all ⟨1, by omega⟩)
    obtain ⟨π, hπ_bij, hπ_avoid⟩ := exists_perm_avoiding_option forb hnot_all
    let p' : Fin m → Fin r → Fin r := fun i => if i == ik then π else p i
    have hp'_prev : ∀ i : Fin m, i.val < k → p' i = p i := fun i hi => by
      have hne : i ≠ ik := fun h => by have := congrArg Fin.val h; simp [ik] at this; omega
      dsimp only [p']; rw [beq_fin_false_of_ne hne]; rfl
    have hp'_ik : p' ik = π := by simp [p']
    let gmap' : Fin (r - 1) → Option (Fin r) := fun t =>
      if t.val = k then
        @dite _ (∃ v : Fin r, ¬ M.isIndep (sInsert (realCol p' (k + 1) (ghostRow m r (by omega) t))
                                                (rectIdx (ghostRow m r (by omega) t) v)))
          (Classical.propDecidable _)
          (fun h => some (Classical.choose h))
          (fun _ => none)
      else gmap t
    have hgmap'_ne : ∀ t : Fin (r - 1), t.val ≠ k → gmap' t = gmap t := fun t hne => by
      dsimp only [gmap']; exact ite_neg hne
    refine ⟨p', gmap', ?_, ?_, ?_⟩
    · intro i hi
      by_cases hik' : i.val < k
      · rw [hp'_prev i hik']; exact hbij_prev i hik'
      · have hieq : i = ik := Fin.ext (by simp [ik]; omega)
        rw [hieq, hp'_ik]; exact hπ_bij
    · intro j
      by_cases hnew : m - 2 * r + 2 ≤ j.val ∧ j.val ≤ m - r ∧ (j.val - (m - 2 * r + 2)) = k
      · let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
        have hj_eq : j = ghostCol m r hm t := Fin.ext (by simp [ghostCol, t]; omega)
        have hreal_empty : realCol p' (k + 1) j = sEmpty (m * r) := by
          funext e
          let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
          let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val hrpos⟩
          have he : e = rectIdx i c := rectIdx_decomp hrpos e
          rw [he, realCol_rectIdx]
          by_cases hik' : i.val < k + 1
          · have hge : ¬ (cycSub i j < r) := by
              simp only [cycSub]
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp [hik', hge, sEmpty]
          · simp [hik', sEmpty]
        rw [hj_eq, activeCol_ghostCol, ← hj_eq, hreal_empty]
        have hcond : t.val + 1 ≤ k + 1 ∧ k + 1 ≤ (ghostRow m r (by omega) t).val := by simp [ghostRow, t]; omega
        rw [ite_pos hcond]
        cases gmap' t with
        | none =>
          obtain ⟨B, hB⟩ := M.nonempty
          exact ⟨B, hB, fun e he => by simp [sEmpty] at he⟩
        | some v =>
          dsimp only
          obtain ⟨B, hB, hBv⟩ := hll (rectIdx (ghostRow m r (by omega) t) v)
          refine ⟨B, hB, fun e he => ?_⟩
          by_cases hx : e = rectIdx (ghostRow m r (by omega) t) v
          · rw [hx]; exact hBv
          · rw [sInsert_ne _ hx] at he; simp [sEmpty] at he
      · have hrel_step : ∀ (f : Subset (m * r) → Subset (m * r)),
            (∀ S x, f (sInsert S x) = sInsert (f S) x) →
            realCol p' (k + 1) j = f (realCol p k j) →
            activeCol hr hm p' gmap' (k + 1) j = f (preCol hr hm p gmap k j) := by
          intro f hf_ins hreal_eq
          dsimp only [activeCol, preCol]
          by_cases hj1 : m - 2 * r + 2 ≤ j.val
          · simp only [hj1, dite_true]
            by_cases hj2 : j.val ≤ m - r
            · simp only [hj2, dite_true]
              let t : Fin (r - 1) := ⟨j.val - (m - 2 * r + 2), by omega⟩
              have ht_ne : t.val ≠ k := fun h => hnew ⟨hj1, hj2, h⟩
              have hiff : (t.val + 1 ≤ k + 1 ∧ k + 1 ≤ (ghostRow m r (by omega) t).val) ↔
                          (t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val) := by
                simp only [ghostRow, t]; omega
              by_cases hact : t.val + 1 ≤ k ∧ k < (ghostRow m r (by omega) t).val
              · have hact1 : t.val + 1 ≤ k + 1 ∧ k + 1 ≤ (ghostRow m r (by omega) t).val := hiff.mpr hact
                rw [ite_pos hact1, ite_pos hact, hgmap'_ne t ht_ne]
                cases gmap t with
                | none => exact hreal_eq
                | some v => dsimp only; rw [hreal_eq, hf_ins]
              · have hnot1 : ¬ (t.val + 1 ≤ k + 1 ∧ k + 1 ≤ (ghostRow m r (by omega) t).val) := fun h => hact (hiff.mp h)
                rw [ite_neg hnot1, ite_neg hact]
                exact hreal_eq
            · simp only [hj2, dite_false]; exact hreal_eq
          · simp only [hj1, dite_false]; exact hreal_eq
        by_cases hd : cycSub ik j < r
        · let d : Fin r := ⟨cycSub ik j, hd⟩
          have hj_col : colOf d = j := (cycSubCol_eq_iff hmpos ik j d.val (by omega)).mpr rfl
          have hreal_eq : realCol p' (k + 1) j = sInsert (realCol p k j) (rectIdx ik (π d)) := by
            have h1 := realCol_step_hit hrpos hk p p' hp'_prev j hd
            rwa [hp'_ik] at h1
          have hact_eq := hrel_step (fun S => sInsert S (rectIdx ik (π d)))
            (fun S x => sInsert_comm S x (rectIdx ik (π d))) hreal_eq
          rw [hact_eq, ← hj_col]
          exact hforb_spec d (π d) (hπ_avoid d)
        · have hreal_eq : realCol p' (k + 1) j = realCol p k j :=
            realCol_step_miss hrpos hk p p' hp'_prev j hd
          have hact_eq := hrel_step id (fun _ _ => rfl) hreal_eq
          rw [hact_eq]
          exact hpre_ind j
    · intro t ht_lo ht_hi v hdep_v
      by_cases htk : t.val = k
      · have hex : ∃ w : Fin r, ¬ M.isIndep (sInsert (realCol p' (k + 1) (ghostRow m r (by omega) t))
                                                    (rectIdx (ghostRow m r (by omega) t) w)) := ⟨v, hdep_v⟩
        have hg_eq : gmap' t = some (Classical.choose hex) := by
          dsimp only [gmap']; rw [ite_pos htk, @dite_pos _ _ (Classical.propDecidable _) _ _ hex]
        have hchoose := Classical.choose_spec hex
        have hreal_ind : M.isIndep (realCol p' (k + 1) (ghostRow m r (by omega) t)) := by
          have hd_l : cycSub ik (ghostRow m r (by omega) t) < r := by
            simp only [cycSub, ik, ghostRow, htk]
            have hval : k + m - (m - r + 1 + k) = r - 1 := by omega
            rw [hval, Nat.mod_eq_of_lt (by omega)]; omega
          let d : Fin r := ⟨cycSub ik (ghostRow m r (by omega) t), hd_l⟩
          have hcol_l : colOf d = ghostRow m r (by omega) t :=
            (cycSubCol_eq_iff hmpos ik (ghostRow m r (by omega) t) d.val (by omega)).mpr rfl
          have hpre_l : preCol hr hm p gmap k (ghostRow m r (by omega) t) = realCol p k (ghostRow m r (by omega) t) :=
            preCol_of_not_ghost hr hm p gmap k (ghostRow m r (by omega) t) (by simp [ghostRow]; omega)
          have hstep_l := realCol_step_hit hrpos hk p p' hp'_prev (ghostRow m r (by omega) t) hd_l
          rw [hp'_ik] at hstep_l
          have hgood_d := hforb_spec d (π d) (hπ_avoid d)
          rw [hcol_l, hpre_l] at hgood_d
          rw [hstep_l]; exact hgood_d
        have hreal_card : subCard (realCol p' (k + 1) (ghostRow m r (by omega) t)) ≤ r - 1 := by
          rw [subCard_realCol hrpos p' (k + 1) (ghostRow m r (by omega) t)]
          have hsub : ∀ i ∈ (List.finRange m).filter (fun i => decide (i.val < k + 1 ∧ cycSub i (ghostRow m r (by omega) t) < r)),
              i ∈ (List.finRange m).filter (fun i => decide (i.val < k + 1)) := fun i hi =>
            List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true (of_decide_eq_true (List.mem_filter.mp hi).2).1⟩
          have hle1 := nodup_length_le_of_subset _ _ ((List.nodup_finRange _).filter _) hsub
          have hlen_lt : ((List.finRange m).filter (fun i => decide (i.val < k + 1))).length ≤ k + 1 := by
            let l1 := (List.finRange m).filter (fun i => decide (i.val < k + 1))
            let l2 := (List.finRange (k + 1)).map (fun x : Fin (k + 1) => (⟨x.val, by omega⟩ : Fin m))
            have hs : ∀ i ∈ l1, i ∈ l2 := fun i hi => by
              have hlt := of_decide_eq_true (List.mem_filter.mp hi).2
              exact List.mem_map.mpr ⟨⟨i.val, hlt⟩, List.mem_finRange _, rfl⟩
            have hle2 := nodup_length_le_of_subset l1 l2 ((List.nodup_finRange _).filter _) hs
            have hl2 : l2.length = k + 1 := by simp [l2]
            show l1.length ≤ k + 1
            omega
          have htlt := t.isLt
          omega
        have hnot_in : ∀ w : Fin r, realCol p' (k + 1) (ghostRow m r (by omega) t) (rectIdx (ghostRow m r (by omega) t) w) = false := fun w => by
          have hge : ¬ ((ghostRow m r (by omega) t).val < k + 1) := by simp [ghostRow]; omega
          rw [realCol_rectIdx, ite_neg hge]
        have hv_eq := copaving_unique_dep_ext (by omega) hrN M hcop _ hreal_ind hreal_card
          (hnot_in (Classical.choose hex)) (hnot_in v) hchoose hdep_v
        rw [hg_eq, (rectIdx_inj hv_eq).2]
      · have ht_lt : t.val + 1 ≤ k := by omega
        have hmiss : ¬ (cycSub ik (ghostRow m r (by omega) t) < r) := by
          simp only [cycSub, ik, ghostRow]
          have hkl : k < m - r + 1 + t.val := by simp [ghostRow] at ht_hi; omega
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have hunch : realCol p' (k + 1) (ghostRow m r (by omega) t) = realCol p k (ghostRow m r (by omega) t) :=
          realCol_step_miss hrpos hk p p' hp'_prev (ghostRow m r (by omega) t) hmiss
        rw [hunch] at hdep_v
        rw [hgmap'_ne t htk]
        exact hghost_prev t ht_lt (by omega) v hdep_v

theorem rota_copaving_circulant_all_m {m r : Nat} (hr : r ≥ 3) (hlo : r + 1 ≤ m)
    (M : Matroid (m * r) r) (hcop : M.isCopaving) (hll : M.isLoopless) :
    ∃ p : Fin m → Fin r → Fin r,
      (∀ i, IsBijective (p i)) ∧
      (∀ j, M.isBasis (circCol p j)) := by
  by_cases h2r : 2 * r ≤ m
  · exact rota_copaving_circulant_ge_2r hr h2r M hcop hll
  · exact rota_copaving_circulant_core hr hlo (by omega) M hcop hll (fun h => by omega)

-- ============================================================================
-- SECTION 13: RANK-1 AND RANK-2 ALL-`m` CIRCULANT THEOREMS (ZERO ROW RELABELING!)
-- ============================================================================

theorem rota_rank1_circulant {m : Nat} (hm : m ≥ 1)
    (M : Matroid (m * 1) 1) (hrows : ∀ i : Fin m, M.isBasis (rectRowSubset i)) :
    ∃ p : Fin m → Fin 1 → Fin 1,
      (∀ i, IsBijective (p i)) ∧
      (∀ j, M.isBasis (circCol p j)) := by
  refine ⟨fun _ => id, fun _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, fun j => ?_⟩
  have heq : circCol (fun _ : Fin m => (id : Fin 1 → Fin 1)) j = rectRowSubset j := by
    funext e
    let i : Fin m := ⟨e.val / 1, Nat.div_lt_of_lt_mul (Nat.mul_comm m 1 ▸ e.isLt)⟩
    let c : Fin 1 := ⟨e.val % 1, Nat.mod_lt e.val (by omega)⟩
    have he : e = rectIdx i c := rectIdx_decomp (by omega) e
    rw [he, circCol_rectIdx, rectRowSubset_rectIdx]
    by_cases hij : i = j
    · subst hij
      have h0 : cycSub i i < 1 := by simp [cycSub]
      simp only [h0, dite_true, id, BEq.rfl]
      have hc0 : c = ⟨0, by omega⟩ := Fin.ext (by have := c.isLt; omega)
      have hd0 : (⟨cycSub i i, h0⟩ : Fin 1) = ⟨0, by omega⟩ := Fin.ext (by simp [cycSub])
      rw [hc0, hd0]; simp
    · have hne : ¬ (cycSub i j < 1) := by
        intro hlt
        have h0 : cycSub i j = 0 := by omega
        have := (cycAdd_eq_iff (by omega) j i 0 (by omega)).mpr h0
        rw [cycAdd_zero] at this
        exact hij this.symm
      simp [hne, beq_fin_false_of_ne hij]
  rw [heq]; exact hrows j

def fin2Flip (x : Fin 2) : Fin 2 := ⟨1 - x.val, by have := x.isLt; omega⟩

theorem fin2Flip_ne (x : Fin 2) : fin2Flip x ≠ x := fun h => by
  have hx := x.isLt
  have hv := congrArg Fin.val h; simp [fin2Flip] at hv; omega

theorem fin2_cases (x : Fin 2) : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
  have h := x.isLt
  by_cases h0 : x.val = 0
  · left; exact Fin.ext h0
  · right; exact Fin.ext (show x.val = 1 by omega)

def sPair {N : Nat} (x y : Fin N) : Subset N :=
  sInsert (sInsert (sEmpty N) x) y

theorem subCard_sPair {N : Nat} {x y : Fin N} (hne : x ≠ y) : subCard (sPair x y) = 2 := by
  have hx : sInsert (sEmpty N) x y = false := by rw [sInsert_ne _ (Ne.symm hne)]; rfl
  have h1 : subCard (sInsert (sEmpty N) x) = 1 := by
    have := subCard_insert_of_false (sEmpty N) x rfl
    have he : subCard (sEmpty N) = 0 := (subCard_eq_zero_iff (sEmpty N)).mpr (fun _ => rfl)
    omega
  have h2 := subCard_insert_of_false (sInsert (sEmpty N) x) y hx
  dsimp only [sPair]; omega

theorem rank2_loopless_of_rows {m : Nat} (M : Matroid (m * 2) 2)
    (hrows : ∀ i : Fin m, M.isBasis (rectRowSubset i)) : M.isLoopless := by
  intro e
  let i : Fin m := ⟨e.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm m 2 ▸ e.isLt)⟩
  let c : Fin 2 := ⟨e.val % 2, Nat.mod_lt e.val (by omega)⟩
  have he : e = rectIdx i c := rectIdx_decomp (by omega) e
  refine ⟨rectRowSubset i, hrows i, ?_⟩
  rw [he, rectRowSubset_rectIdx]; simp

theorem rank2_para_trans {N : Nat} (M : Matroid N 2) (hll : M.isLoopless)
    {x y z : Fin N}
    (hxy : x = y ∨ ¬ M.isIndep (sPair x y))
    (hyz : y = z ∨ ¬ M.isIndep (sPair y z)) :
    x = z ∨ ¬ M.isIndep (sPair x z) := by
  by_cases hxz : x = z
  · exact Or.inl hxz
  · right
    intro hind
    cases hxy with
    | inl heq =>
      subst heq
      cases hyz with
      | inl heq2 => exact hxz heq2
      | inr hdep => exact hdep hind
    | inr hdep_xy =>
      cases hyz with
      | inl heq2 => subst heq2; exact hdep_xy hind
      | inr hdep_yz =>
        have hbas_xz : M.isBasis (sPair x z) := M.isBasis_of_isIndep_card hind (subCard_sPair hxz)
        obtain ⟨B, hB, hBy⟩ := hll y
        have hny_xz : sPair x z y = false := by
          have hyx : y ≠ x := fun h => by subst h; exact hdep_yz hind
          have hyz' : y ≠ z := fun h => by subst h; exact hdep_xy hind
          dsimp only [sPair]; rw [sInsert_ne _ hyz', sInsert_ne _ hyx]; rfl
        obtain ⟨u, hu_xz, _, hB'⟩ := M.coexchange hbas_xz hB hBy hny_xz
        have hu_mem : u = x ∨ u = z := by
          dsimp only [sPair] at hu_xz
          by_cases huz : u = z
          · exact Or.inr huz
          · rw [sInsert_ne _ huz] at hu_xz
            by_cases hux : u = x
            · exact Or.inl hux
            · rw [sInsert_ne _ hux] at hu_xz; simp [sEmpty] at hu_xz
        cases hu_mem with
        | inl hux =>
          rw [hux] at hB'
          apply hdep_yz
          refine ⟨sInsert (sErase (sPair x z) x) y, hB', fun e he => ?_⟩
          by_cases hey : e = y
          · rw [hey, sInsert_self]
          · rw [sInsert_ne _ hey]
            dsimp only [sPair] at he
            by_cases hez : e = z
            · rw [hez, sErase_ne _ (Ne.symm hxz)]; exact sInsert_self _ _
            · rw [sInsert_ne _ hez] at he
              rw [sInsert_ne _ hey] at he; simp [sEmpty] at he
        | inr huz =>
          rw [huz] at hB'
          apply hdep_xy
          refine ⟨sInsert (sErase (sPair x z) z) y, hB', fun e he => ?_⟩
          by_cases hey : e = y
          · rw [hey, sInsert_self]
          · rw [sInsert_ne _ hey]
            dsimp only [sPair] at he
            rw [sInsert_ne _ hey] at he
            by_cases hex : e = x
            · rw [hex, sErase_ne _ hxz]; dsimp only [sPair]; rw [sInsert_ne _ hxz]; exact sInsert_self _ _
            · rw [sInsert_ne _ hex] at he; simp [sEmpty] at he

theorem rota_rank2_circulant {m : Nat} (hm : m ≥ 2)
    (M : Matroid (m * 2) 2) (hrows : ∀ i : Fin m, M.isBasis (rectRowSubset i)) :
    ∃ p : Fin m → Fin 2 → Fin 2,
      (∀ i, IsBijective (p i)) ∧
      (∀ j, M.isBasis (circCol p j)) := by
  have hmpos : m > 0 := by omega
  have hll : M.isLoopless := rank2_loopless_of_rows M hrows
  let para : Fin (m * 2) → Fin (m * 2) → Prop := fun x y => x = y ∨ ¬ M.isIndep (sPair x y)
  have hpara_symm : ∀ x y, para x y → para y x := fun x y h => by
    cases h with
    | inl heq => exact Or.inl heq.symm
    | inr hdep =>
      right; intro hi; apply hdep
      have heq : sPair x y = sPair y x := sInsert_comm (sEmpty _) x y
      rwa [heq]
  have hrow_npara : ∀ (i : Fin m) (c : Fin 2), ¬ para (rectIdx i c) (rectIdx i (fin2Flip c)) := by
    intro i c hp
    have hne : rectIdx i c ≠ rectIdx i (fin2Flip c) := fun h =>
      fin2Flip_ne c (rectIdx_inj h).2.symm
    cases hp with
    | inl heq => exact hne heq
    | inr hdep =>
      apply hdep
      refine ⟨rectRowSubset i, hrows i, fun e he => ?_⟩
      dsimp only [sPair] at he
      by_cases h2 : e = rectIdx i (fin2Flip c)
      · subst h2; rw [rectRowSubset_rectIdx]; simp
      · rw [sInsert_ne _ h2] at he
        by_cases h1 : e = rectIdx i c
        · subst h1; rw [rectRowSubset_rectIdx]; simp
        · rw [sInsert_ne _ h1] at he; simp [sEmpty] at he
  let p_of : (Fin m → Fin 2) → Fin m → Fin 2 → Fin 2 := fun b i d =>
    if d.val == 0 then b i else fin2Flip (b i)
  have hp_bij : ∀ b i, IsBijective (p_of b i) := fun b i => by
    apply isBijective_of_inj_fin
    intro x y hxy
    dsimp only [p_of] at hxy
    cases fin2_cases x with
    | inl hx =>
      subst hx
      cases fin2_cases y with
      | inl hy => subst hy; rfl
      | inr hy => subst hy; simp at hxy; exact absurd hxy.symm (fin2Flip_ne (b i))
    | inr hx =>
      subst hx
      cases fin2_cases y with
      | inl hy => subst hy; simp at hxy; exact absurd hxy (fin2Flip_ne (b i))
      | inr hy => subst hy; rfl
  have hcol_eq : ∀ b j, circCol (p_of b) j =
      sPair (rectIdx j (b j)) (rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1)))) := by
    intro b j
    funext e
    let i : Fin m := ⟨e.val / 2, Nat.div_lt_of_lt_mul (Nat.mul_comm m 2 ▸ e.isLt)⟩
    let c : Fin 2 := ⟨e.val % 2, Nat.mod_lt e.val (by omega)⟩
    have he : e = rectIdx i c := rectIdx_decomp (by omega) e
    rw [he, circCol_rectIdx]
    dsimp only [sPair]
    have h0_iff : i = j ↔ cycSub i j = 0 := by
      rw [← cycAdd_eq_iff hmpos j i 0 (by omega), cycAdd_zero]; exact ⟨Eq.symm, Eq.symm⟩
    have h1_iff : i = cycAdd hmpos j 1 ↔ cycSub i j = 1 := by
      rw [← cycAdd_eq_iff hmpos j i 1 (by omega)]; exact ⟨Eq.symm, Eq.symm⟩
    by_cases h1 : i = cycAdd hmpos j 1
    · rw [h1]
      have hcs : cycSub (cycAdd hmpos j 1) j = 1 := cycSub_cycAdd hmpos j 1 (by omega)
      have hd : cycSub (cycAdd hmpos j 1) j < 2 := by omega
      rw [dite_pos hd]; dsimp only [p_of]; simp only [hcs]
      by_cases hc : fin2Flip (b (cycAdd hmpos j 1)) = c
      · rw [hc, sInsert_self]; simp
      · have hne1 : rectIdx (cycAdd hmpos j 1) c ≠ rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1))) :=
          fun h => hc (rectIdx_inj h).2.symm
        have hne_row : cycAdd hmpos j 1 ≠ j := fun h => by
          have := cycSub_cycAdd hmpos j 1 (by omega); rw [h] at this; simp [cycSub] at this
        have hne0 : rectIdx (cycAdd hmpos j 1) c ≠ rectIdx j (b j) := fun h => hne_row (rectIdx_inj h).1
        rw [sInsert_ne _ hne1, sInsert_ne _ hne0]
        change ((if (1 == 0) = true then b (cycAdd hmpos j 1) else fin2Flip (b (cycAdd hmpos j 1))) == c) = false
        simp [beq_fin_false_of_ne hc]
    · have hne1 : rectIdx i c ≠ rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1))) :=
        fun h => h1 (rectIdx_inj h).1
      rw [sInsert_ne _ hne1]
      by_cases h0 : i = j
      · rw [h0]
        have hcs : cycSub j j = 0 := by simp [cycSub]
        have hd : cycSub j j < 2 := by omega
        rw [dite_pos hd]; dsimp only [p_of]; simp only [hcs]
        by_cases hc : b j = c
        · rw [hc, sInsert_self]; simp
        · have hne0 : rectIdx j c ≠ rectIdx j (b j) := fun h => hc (rectIdx_inj h).2.symm
          rw [sInsert_ne _ hne0]
          change ((if (0 == 0) = true then b j else fin2Flip (b j)) == c) = false
          simp [beq_fin_false_of_ne hc]
      · have hne0 : rectIdx i c ≠ rectIdx j (b j) := fun h => h0 (rectIdx_inj h).1
        have hnot_lt : ¬ (cycSub i j < 2) := by
          intro hlt
          have h01 : cycSub i j = 0 ∨ cycSub i j = 1 := by omega
          cases h01 with
          | inl hz => exact h0 (h0_iff.mpr hz)
          | inr ho => exact h1 (h1_iff.mpr ho)
        rw [sInsert_ne _ hne0]; simp [hnot_lt, sEmpty]
  have finish_b : ∀ b : Fin m → Fin 2,
      (∀ j : Fin m, ¬ para (rectIdx j (b j)) (rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1))))) →
      ∃ p : Fin m → Fin 2 → Fin 2, (∀ i, IsBijective (p i)) ∧ (∀ j, M.isBasis (circCol p j)) := by
    intro b hok
    refine ⟨p_of b, hp_bij b, fun j => ?_⟩
    rw [hcol_eq b j]
    have hnp := hok j
    have hne : rectIdx j (b j) ≠ rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1))) :=
      fun h => hnp (Or.inl h)
    have hind : M.isIndep (sPair (rectIdx j (b j)) (rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1))))) :=
      Classical.byContradiction fun hdep => hnp (Or.inr hdep)
    exact M.isBasis_of_isIndep_card hind (subCard_sPair hne)
  have exists_nonpara : ∀ (x : Fin (m * 2)) (i : Fin m), ∃ c : Fin 2, ¬ para x (rectIdx i c) := fun x i =>
    Classical.byContradiction fun h => by
      have h0 : para x (rectIdx i ⟨0, by omega⟩) :=
        Classical.byContradiction fun hn => h ⟨⟨0, by omega⟩, hn⟩
      have h1 : para x (rectIdx i ⟨1, by omega⟩) :=
        Classical.byContradiction fun hn => h ⟨⟨1, by omega⟩, hn⟩
      have h01 : para (rectIdx i ⟨0, by omega⟩) (rectIdx i ⟨1, by omega⟩) :=
        rank2_para_trans M hll (hpara_symm _ _ h0) h1
      exact hrow_npara i ⟨0, by omega⟩ h01
  by_cases hbreak : ∃ (j₀ : Fin m) (u₀ : Fin 2),
      ¬ para (rectIdx j₀ u₀) (rectIdx (cycAdd hmpos j₀ 1) ⟨0, by omega⟩) ∧
      ¬ para (rectIdx j₀ u₀) (rectIdx (cycAdd hmpos j₀ 1) ⟨1, by omega⟩)
  · obtain ⟨j₀, u₀, hn0, hn1⟩ := hbreak
    let walk : Nat → Fin 2 := Nat.rec u₀ (fun k prev =>
      Classical.choose (exists_nonpara (rectIdx (cycSubCol hmpos j₀ k) (fin2Flip prev)) (cycSubCol hmpos j₀ (k + 1))))
    let b : Fin m → Fin 2 := fun i => walk (cycSub j₀ i)
    apply finish_b b
    intro j
    by_cases hjj0 : j = j₀
    · subst hjj0
      have h0 : cycSub j j = 0 := by simp [cycSub]
      have hbj : b j = u₀ := by dsimp only [b]; rw [h0]; rfl
      rw [hbj]
      cases fin2_cases (fin2Flip (b (cycAdd hmpos j 1))) with
      | inl hc0 => rw [hc0]; exact hn0
      | inr hc1 => rw [hc1]; exact hn1
    · let jnext := cycAdd hmpos j 1
      let d := cycSub j₀ jnext
      have hd_lt_m : d < m := cycSub_lt hmpos j₀ jnext
      have hsucc : cycSub j₀ j = d + 1 := by
        have hstep := cycSub_cycAdd_step hmpos j₀ j 1 (by omega)
        have hne0 : cycSub j₀ j ≠ 0 := fun h0 => by
          have := (cycAdd_eq_iff hmpos j j₀ 0 (by omega)).mpr h0
          rw [cycAdd_zero] at this; exact hjj0 this
        have hlt := cycSub_lt hmpos j₀ j
        have hd_eq : d = cycSub j₀ j - 1 := by
          dsimp only [d, jnext]; rw [hstep]
          have hsum : cycSub j₀ j + (m - 1) = (cycSub j₀ j - 1) + m := by omega
          rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      have hj_eq : cycSubCol hmpos j₀ (d + 1) = j :=
        (cycSubCol_eq_iff hmpos j₀ j (d + 1) (by have := cycSub_lt hmpos j₀ j; omega)).mpr hsucc
      have hjnext_eq : cycSubCol hmpos j₀ d = jnext :=
        (cycSubCol_eq_iff hmpos j₀ jnext d hd_lt_m).mpr rfl
      have hspec := Classical.choose_spec
        (exists_nonpara (rectIdx (cycSubCol hmpos j₀ d) (fin2Flip (walk d))) (cycSubCol hmpos j₀ (d + 1)))
      have hbj : b j = walk (d + 1) := by dsimp only [b]; rw [hsucc]
      have hbnext : b jnext = walk d := rfl
      rw [hbj, hbnext]
      intro hpar
      change para (rectIdx j (walk (d + 1))) (rectIdx jnext (fin2Flip (walk d))) at hpar
      rw [← hjnext_eq, ← hj_eq] at hpar
      exact hspec (hpara_symm _ _ hpar)
  · have hstep_all : ∀ (j : Fin m) (u : Fin 2), ∃ w : Fin 2, para (rectIdx j u) (rectIdx (cycAdd hmpos j 1) w) := by
      intro j u
      exact Classical.byContradiction fun h => hbreak ⟨j, u,
        fun h0 => h ⟨⟨0, by omega⟩, h0⟩,
        fun h1 => h ⟨⟨1, by omega⟩, h1⟩⟩
    let e00 : Fin (m * 2) := rectIdx (⟨0, hmpos⟩ : Fin m) (⟨0, by omega⟩ : Fin 2)
    have hex_par : ∀ i : Fin m, ∃ c : Fin 2, para e00 (rectIdx i c) := by
      suffices h : ∀ (k : Nat) (hk : k < m), ∃ c : Fin 2, para e00 (rectIdx ⟨k, hk⟩ c) by
        intro i; exact h i.val i.isLt
      intro k
      induction k with
      | zero => intro _; exact ⟨⟨0, by omega⟩, Or.inl rfl⟩
      | succ k ih =>
        intro hk
        obtain ⟨c, hc⟩ := ih (by omega)
        obtain ⟨w, hw⟩ := hstep_all ⟨k, by omega⟩ c
        have hadd : cycAdd hmpos ⟨k, by omega⟩ 1 = ⟨k + 1, hk⟩ := by
          apply Fin.ext; simp [cycAdd, Nat.mod_eq_of_lt hk]
        rw [hadd] at hw
        exact ⟨w, rank2_para_trans M hll hc hw⟩
    let b : Fin m → Fin 2 := fun i => Classical.choose (hex_par i)
    apply finish_b b
    intro j hp
    have h1 : para e00 (rectIdx j (b j)) := Classical.choose_spec (hex_par j)
    have h2 : para e00 (rectIdx (cycAdd hmpos j 1) (b (cycAdd hmpos j 1))) :=
      Classical.choose_spec (hex_par (cycAdd hmpos j 1))
    have h3 : para e00 (rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1)))) :=
      rank2_para_trans M hll h1 hp
    have h4 : para (rectIdx (cycAdd hmpos j 1) (b (cycAdd hmpos j 1)))
                   (rectIdx (cycAdd hmpos j 1) (fin2Flip (b (cycAdd hmpos j 1)))) :=
      rank2_para_trans M hll (hpara_symm _ _ h2) h3
    exact hrow_npara (cycAdd hmpos j 1) (b (cycAdd hmpos j 1)) h4

-- ============================================================================
-- SECTION 14: RECTANGULAR DIRECT SUMS & UNIVERSAL CIRCULANT CLOSURE
-- ============================================================================

def HasCirculantDecomp {m r : Nat} (M : Matroid (m * r) r) : Prop :=
  ∃ p : Fin m → Fin r → Fin r,
    (∀ i, IsBijective (p i)) ∧
    (∀ j, M.isBasis (circCol p j))

def rectProjLeft {m r₁ r₂ : Nat} (S : Subset (m * (r₁ + r₂))) : Subset (m * r₁) :=
  fun e =>
    if h1 : r₁ > 0 then
      let i : Fin m := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₁ ▸ e.isLt)⟩
      let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
      S (rectIdx i ⟨c.val, by omega⟩)
    else false

def rectProjRight {m r₁ r₂ : Nat} (S : Subset (m * (r₁ + r₂))) : Subset (m * r₂) :=
  fun e =>
    if h2 : r₂ > 0 then
      let i : Fin m := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₂ ▸ e.isLt)⟩
      let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
      S (rectIdx i ⟨r₁ + c.val, by omega⟩)
    else false

theorem rectProjLeft_rectIdx {m r₁ r₂ : Nat} (S : Subset (m * (r₁ + r₂)))
    (i : Fin m) (c : Fin r₁) :
    rectProjLeft S (rectIdx i c) = S (rectIdx i ⟨c.val, by omega⟩) := by
  have h1 : r₁ > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r₁ + c.val) / r₁ = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h1, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r₁ + c.val) % r₁ = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [rectProjLeft, rectIdx, h1, dite_true, hdiv, hmod]

theorem rectProjRight_rectIdx {m r₁ r₂ : Nat} (S : Subset (m * (r₁ + r₂)))
    (i : Fin m) (c : Fin r₂) :
    rectProjRight S (rectIdx i c) = S (rectIdx i ⟨r₁ + c.val, by omega⟩) := by
  have h2 : r₂ > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * r₂ + c.val) / r₂ = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * r₂ + c.val) % r₂ = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [rectProjRight, rectIdx, h2, dite_true, hdiv, hmod]

def rectCombineSub {m r₁ r₂ : Nat} (B₁ : Subset (m * r₁)) (B₂ : Subset (m * r₂)) :
    Subset (m * (r₁ + r₂)) :=
  fun e =>
    if hr : r₁ + r₂ > 0 then
      let i : Fin m := ⟨e.val / (r₁ + r₂), Nat.div_lt_of_lt_mul (Nat.mul_comm m (r₁ + r₂) ▸ e.isLt)⟩
      let c : Fin (r₁ + r₂) := ⟨e.val % (r₁ + r₂), Nat.mod_lt e.val hr⟩
      if hc : c.val < r₁ then B₁ (rectIdx i ⟨c.val, hc⟩)
      else B₂ (rectIdx i ⟨c.val - r₁, by omega⟩)
    else false

theorem rectCombineSub_rectIdx {m r₁ r₂ : Nat} (B₁ : Subset (m * r₁)) (B₂ : Subset (m * r₂))
    (i : Fin m) (c : Fin (r₁ + r₂)) :
    rectCombineSub B₁ B₂ (rectIdx i c) =
      if hc : c.val < r₁ then B₁ (rectIdx i ⟨c.val, hc⟩) else B₂ (rectIdx i ⟨c.val - r₁, by omega⟩) := by
  have hr : r₁ + r₂ > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) c.isLt
  have hdiv : (i.val * (r₁ + r₂) + c.val) / (r₁ + r₂) = i.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (i.val * (r₁ + r₂) + c.val) % (r₁ + r₂) = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [rectCombineSub, rectIdx, hr, dite_true, hdiv, hmod]

theorem subCard_eq_rectProjLeft_add_rectProjRight {m r₁ r₂ : Nat} (h1 : r₁ > 0) (h2 : r₂ > 0)
    (S : Subset (m * (r₁ + r₂))) :
    subCard S = subCard (rectProjLeft S) + subCard (rectProjRight S) := by
  have hr : r₁ + r₂ > 0 := by omega
  let l := (List.finRange (m * (r₁ + r₂))).filter S
  let lL : List (Fin (m * (r₁ + r₂))) := ((List.finRange (m * r₁)).filter (rectProjLeft S)).map (fun e =>
    @rectIdx m (r₁ + r₂) ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₁ ▸ e.isLt)⟩
             ⟨e.val % r₁, by have := Nat.mod_lt e.val h1; omega⟩)
  let lR : List (Fin (m * (r₁ + r₂))) := ((List.finRange (m * r₂)).filter (rectProjRight S)).map (fun e =>
    @rectIdx m (r₁ + r₂) ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₂ ▸ e.isLt)⟩
             ⟨r₁ + e.val % r₂, by have := Nat.mod_lt e.val h2; omega⟩)
  have hndL : lL.Nodup := nodup_map_of_inj ((List.nodup_finRange _).filter _) (fun a _ b _ hab => by
    have ⟨hr', hc'⟩ := rectIdx_inj hab
    have hdiv : a.val / r₁ = b.val / r₁ := congrArg (fun z : Fin m => z.val) hr'
    have hmod : a.val % r₁ = b.val % r₁ := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
    apply Fin.ext
    have ha := Nat.div_add_mod a.val r₁; have hb := Nat.div_add_mod b.val r₁
    rw [hdiv, hmod] at ha; omega)
  have hndR : lR.Nodup := nodup_map_of_inj ((List.nodup_finRange _).filter _) (fun a _ b _ hab => by
    have ⟨hr', hc'⟩ := rectIdx_inj hab
    have hdiv : a.val / r₂ = b.val / r₂ := congrArg (fun z : Fin m => z.val) hr'
    have hmod : r₁ + a.val % r₂ = r₁ + b.val % r₂ := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
    have hmod' : a.val % r₂ = b.val % r₂ := by omega
    apply Fin.ext
    have ha := Nat.div_add_mod a.val r₂; have hb := Nat.div_add_mod b.val r₂
    rw [hdiv, hmod'] at ha; omega)
  have hdisj : ∀ x ∈ lL, ∀ y ∈ lR, x ≠ y := by
    intro x hx y hy hxy; subst hxy
    obtain ⟨a, _, ha⟩ := List.mem_map.mp hx
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hy
    have hc : a.val % r₁ = r₁ + b.val % r₂ := congrArg (fun z : Fin (r₁ + r₂) => z.val) (rectIdx_inj (ha.trans hb.symm)).2
    have ha_lt := Nat.mod_lt a.val h1; omega
  have hnd_app : (lL ++ lR).Nodup := List.nodup_append.mpr ⟨hndL, hndR, hdisj⟩
  have hsub1 : ∀ x ∈ l, x ∈ lL ++ lR := by
    intro x hx
    have hsx := (List.mem_filter.mp hx).2
    let i : Fin m := ⟨x.val / (r₁ + r₂), Nat.div_lt_of_lt_mul (Nat.mul_comm m (r₁ + r₂) ▸ x.isLt)⟩
    let c : Fin (r₁ + r₂) := ⟨x.val % (r₁ + r₂), Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx i c := rectIdx_decomp hr x
    by_cases hc : c.val < r₁
    · refine List.mem_append_left _ (List.mem_map.mpr ⟨rectIdx i ⟨c.val, hc⟩, ?_, ?_⟩)
      · refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        rw [rectProjLeft_rectIdx]; exact hx_eq ▸ hsx
      · have hdiv : (i.val * r₁ + c.val) / r₁ = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h1, Nat.div_eq_of_lt hc, Nat.add_zero]
        have hmod : (i.val * r₁ + c.val) % r₁ = c.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
        rw [hx_eq]; congr 1 <;> exact Fin.ext (by assumption)
    · refine List.mem_append_right _ (List.mem_map.mpr ⟨rectIdx i ⟨c.val - r₁, by omega⟩, ?_, ?_⟩)
      · refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        rw [rectProjRight_rectIdx]
        have hce : (⟨r₁ + (c.val - r₁), by omega⟩ : Fin (r₁ + r₂)) = c := Fin.ext (by show r₁ + (c.val - r₁) = c.val; omega)
        rw [hce]; exact hx_eq ▸ hsx
      · have hsub_lt : c.val - r₁ < r₂ := by omega
        have hdiv : (i.val * r₂ + (c.val - r₁)) / r₂ = i.val := by
          rw [Nat.mul_comm, Nat.mul_add_div h2, Nat.div_eq_of_lt hsub_lt, Nat.add_zero]
        have hmod : (i.val * r₂ + (c.val - r₁)) % r₂ = c.val - r₁ := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hsub_lt]
        calc @rectIdx m (r₁ + r₂)
              ⟨(rectIdx i ⟨c.val - r₁, hsub_lt⟩).val / r₂, _⟩
              ⟨r₁ + (rectIdx i ⟨c.val - r₁, hsub_lt⟩).val % r₂, _⟩
            = rectIdx i c := by
              congr 1
              · exact Fin.ext hdiv
              · exact Fin.ext (by show r₁ + (i.val * r₂ + (c.val - r₁)) % r₂ = c.val; rw [hmod]; omega)
          _ = x := hx_eq.symm
  have hsub2 : ∀ x ∈ lL ++ lR, x ∈ l := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl hxL =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxL
      have hpe := (List.mem_filter.mp he).2
      simp only [rectProjLeft, h1, dite_true] at hpe
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hpe⟩
    | inr hxR =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hxR
      have hpe := (List.mem_filter.mp he).2
      simp only [rectProjRight, h2, dite_true] at hpe
      exact List.mem_filter.mpr ⟨List.mem_finRange _, hpe⟩
  have hle1 := nodup_length_le_of_subset l (lL ++ lR) ((List.nodup_finRange _).filter _) hsub1
  have hle2 := nodup_length_le_of_subset (lL ++ lR) l hnd_app hsub2
  have hlen : (lL ++ lR).length = subCard (rectProjLeft S) + subCard (rectProjRight S) := by
    rw [List.length_append, List.length_map, List.length_map]; rfl
  show l.length = subCard (rectProjLeft S) + subCard (rectProjRight S)
  omega

def Matroid.directSumRect {m r₁ r₂ : Nat} (h1 : r₁ > 0) (h2 : r₂ > 0)
    (M₁ : Matroid (m * r₁) r₁) (M₂ : Matroid (m * r₂) r₂) :
    Matroid (m * (r₁ + r₂)) (r₁ + r₂) where
  isBasis S := M₁.isBasis (rectProjLeft S) ∧ M₂.isBasis (rectProjRight S)
  card_eq S hS := by
    rw [subCard_eq_rectProjLeft_add_rectProjRight h1 h2 S, M₁.card_eq _ hS.1, M₂.card_eq _ hS.2]
  nonempty := by
    obtain ⟨B₁, hB₁⟩ := M₁.nonempty
    obtain ⟨B₂, hB₂⟩ := M₂.nonempty
    refine ⟨rectCombineSub B₁ B₂, ?_, ?_⟩
    · have heq : rectProjLeft (rectCombineSub B₁ B₂) = B₁ := by
        funext e
        let i : Fin m := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₁ ▸ e.isLt)⟩
        let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
        have he : e = rectIdx i c := rectIdx_decomp h1 e
        rw [he, rectProjLeft_rectIdx, rectCombineSub_rectIdx]
        simp only [c.isLt, dite_true]
      rwa [heq]
    · have heq : rectProjRight (rectCombineSub B₁ B₂) = B₂ := by
        funext e
        let i : Fin m := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₂ ▸ e.isLt)⟩
        let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
        have he : e = rectIdx i c := rectIdx_decomp h2 e
        rw [he, rectProjRight_rectIdx, rectCombineSub_rectIdx]
        have hnot : ¬ (r₁ + c.val < r₁) := by omega
        simp only [hnot, dite_false]
        have hc' : (⟨r₁ + c.val - r₁, by omega⟩ : Fin r₂) = c := Fin.ext (by show r₁ + c.val - r₁ = c.val; omega)
        rw [hc']
      rwa [heq]
  exchange B₁ B₂ hB₁ hB₂ x hx1 hx2 := by
    have hr : r₁ + r₂ > 0 := by omega
    let ix : Fin m := ⟨x.val / (r₁ + r₂), Nat.div_lt_of_lt_mul (Nat.mul_comm m (r₁ + r₂) ▸ x.isLt)⟩
    let cx : Fin (r₁ + r₂) := ⟨x.val % (r₁ + r₂), Nat.mod_lt x.val hr⟩
    have hx_eq : x = rectIdx ix cx := rectIdx_decomp hr x
    by_cases hcx : cx.val < r₁
    · let xL : Fin (m * r₁) := rectIdx ix ⟨cx.val, hcx⟩
      have hx1L : rectProjLeft B₁ xL = true := by rw [rectProjLeft_rectIdx]; exact hx_eq ▸ hx1
      have hx2L : rectProjLeft B₂ xL = false := by rw [rectProjLeft_rectIdx]; exact hx_eq ▸ hx2
      obtain ⟨yL, hy2L, hy1L, hbasL⟩ := M₁.exchange _ _ hB₁.1 hB₂.1 xL hx1L hx2L
      let iy : Fin m := ⟨yL.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₁ ▸ yL.isLt)⟩
      let cy : Fin r₁ := ⟨yL.val % r₁, Nat.mod_lt yL.val h1⟩
      have hyL_eq : yL = rectIdx iy cy := rectIdx_decomp h1 yL
      let y : Fin (m * (r₁ + r₂)) := rectIdx iy ⟨cy.val, by omega⟩
      have hy2 : B₂ y = true := by rw [hyL_eq, rectProjLeft_rectIdx] at hy2L; exact hy2L
      have hy1 : B₁ y = false := by rw [hyL_eq, rectProjLeft_rectIdx] at hy1L; exact hy1L
      refine ⟨y, hy2, hy1, ?_, ?_⟩
      · have heqL : rectProjLeft (sInsert (sErase B₁ x) y) = sInsert (sErase (rectProjLeft B₁) xL) yL := by
          funext e
          let i : Fin m := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₁ ▸ e.isLt)⟩
          let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
          have he : e = rectIdx i c := rectIdx_decomp h1 e
          rw [he, rectProjLeft_rectIdx]
          have hy_iff : rectIdx i ⟨c.val, by omega⟩ = y ↔ rectIdx i c = yL := by
            constructor
            · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hv : c.val = cy.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
              rw [hyL_eq, hr']; congr 1; exact Fin.ext hv
            · intro h; rw [hyL_eq] at h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hv : c.val = cy.val := congrArg (fun z : Fin r₁ => z.val) hc'
              dsimp only [y]; rw [hr']; congr 1; exact Fin.ext hv
          have hx_iff : rectIdx i ⟨c.val, by omega⟩ = x ↔ rectIdx i c = xL := by
            constructor
            · intro h; rw [hx_eq] at h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hv : c.val = cx.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
              dsimp only [xL]; rw [hr']; congr 1; exact Fin.ext hv
            · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hv : c.val = cx.val := congrArg (fun z : Fin r₁ => z.val) hc'
              rw [hx_eq, hr']; congr 1; exact Fin.ext hv
          by_cases hey : rectIdx i c = yL
          · rw [hy_iff.mpr hey, sInsert_self, hey, sInsert_self]
          · have hny : rectIdx i ⟨c.val, by omega⟩ ≠ y := fun h => hey (hy_iff.mp h)
            rw [sInsert_ne _ hny, sInsert_ne _ hey]
            by_cases hex : rectIdx i c = xL
            · rw [hx_iff.mpr hex, sErase_self, hex, sErase_self]
            · have hnx : rectIdx i ⟨c.val, by omega⟩ ≠ x := fun h => hex (hx_iff.mp h)
              rw [sErase_ne _ hnx, sErase_ne _ hex, rectProjLeft_rectIdx]
        rwa [heqL]
      · have heqR : rectProjRight (sInsert (sErase B₁ x) y) = rectProjRight B₁ := by
          funext e
          let i : Fin m := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₂ ▸ e.isLt)⟩
          let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
          have he : e = rectIdx i c := rectIdx_decomp h2 e
          rw [he, rectProjRight_rectIdx, rectProjRight_rectIdx]
          have hny : rectIdx i ⟨r₁ + c.val, by omega⟩ ≠ y := fun h => by
            have hv : r₁ + c.val = cy.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) (rectIdx_inj h).2
            have hlt := cy.isLt; omega
          have hnx : rectIdx i ⟨r₁ + c.val, by omega⟩ ≠ x := fun h => by
            rw [hx_eq] at h
            have hv : r₁ + c.val = cx.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) (rectIdx_inj h).2
            omega
          rw [sInsert_ne _ hny, sErase_ne _ hnx]
        rw [heqR]; exact hB₁.2
    · let xR : Fin (m * r₂) := rectIdx ix ⟨cx.val - r₁, by have := cx.isLt; omega⟩
      have hce : (⟨r₁ + (cx.val - r₁), by have := cx.isLt; omega⟩ : Fin (r₁ + r₂)) = cx :=
        Fin.ext (by show r₁ + (cx.val - r₁) = cx.val; omega)
      have hx1R : rectProjRight B₁ xR = true := by rw [rectProjRight_rectIdx, hce]; exact hx_eq ▸ hx1
      have hx2R : rectProjRight B₂ xR = false := by rw [rectProjRight_rectIdx, hce]; exact hx_eq ▸ hx2
      obtain ⟨yR, hy2R, hy1R, hbasR⟩ := M₂.exchange _ _ hB₁.2 hB₂.2 xR hx1R hx2R
      let iy : Fin m := ⟨yR.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₂ ▸ yR.isLt)⟩
      let cy : Fin r₂ := ⟨yR.val % r₂, Nat.mod_lt yR.val h2⟩
      have hyR_eq : yR = rectIdx iy cy := rectIdx_decomp h2 yR
      let y : Fin (m * (r₁ + r₂)) := rectIdx iy ⟨r₁ + cy.val, by omega⟩
      have hy2 : B₂ y = true := by rw [hyR_eq, rectProjRight_rectIdx] at hy2R; exact hy2R
      have hy1 : B₁ y = false := by rw [hyR_eq, rectProjRight_rectIdx] at hy1R; exact hy1R
      refine ⟨y, hy2, hy1, ?_, ?_⟩
      · have heqL : rectProjLeft (sInsert (sErase B₁ x) y) = rectProjLeft B₁ := by
          funext e
          let i : Fin m := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₁ ▸ e.isLt)⟩
          let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
          have he : e = rectIdx i c := rectIdx_decomp h1 e
          rw [he, rectProjLeft_rectIdx, rectProjLeft_rectIdx]
          have hny : rectIdx i ⟨c.val, by omega⟩ ≠ y := fun h => by
            have hv : c.val = r₁ + cy.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) (rectIdx_inj h).2
            have hlt := c.isLt; omega
          have hnx : rectIdx i ⟨c.val, by omega⟩ ≠ x := fun h => by
            have hv : c.val = cx.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) (rectIdx_inj (h.trans hx_eq)).2
            have hlt := c.isLt; omega
          rw [sInsert_ne _ hny, sErase_ne _ hnx]
        rw [heqL]; exact hB₁.1
      · have heqR : rectProjRight (sInsert (sErase B₁ x) y) = sInsert (sErase (rectProjRight B₁) xR) yR := by
          funext e
          let i : Fin m := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₂ ▸ e.isLt)⟩
          let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
          have he : e = rectIdx i c := rectIdx_decomp h2 e
          rw [he, rectProjRight_rectIdx]
          have hy_iff : rectIdx i ⟨r₁ + c.val, by omega⟩ = y ↔ rectIdx i c = yR := by
            constructor
            · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hcval : r₁ + c.val = r₁ + cy.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
              rw [hyR_eq, hr']; congr 1; exact Fin.ext (by omega)
            · intro h; rw [hyR_eq] at h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hcval : c.val = cy.val := congrArg (fun z : Fin r₂ => z.val) hc'
              dsimp only [y]; rw [hr']; congr 1; exact Fin.ext (by show r₁ + c.val = r₁ + cy.val; omega)
          have hx_iff : rectIdx i ⟨r₁ + c.val, by omega⟩ = x ↔ rectIdx i c = xR := by
            constructor
            · intro h; have ⟨hr', hc'⟩ := rectIdx_inj (h.trans hx_eq)
              have hcval : r₁ + c.val = cx.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) hc'
              dsimp only [xR]; rw [hr']; congr 1; exact Fin.ext (by show c.val = cx.val - r₁; omega)
            · intro h; have ⟨hr', hc'⟩ := rectIdx_inj h
              have hcval : c.val = cx.val - r₁ := congrArg (fun z : Fin r₂ => z.val) hc'
              calc rectIdx i ⟨r₁ + c.val, by omega⟩ = rectIdx ix cx := by
                    rw [hr']; congr 1; exact Fin.ext (by show r₁ + c.val = cx.val; omega)
                _ = x := hx_eq.symm
          by_cases hey : rectIdx i c = yR
          · rw [hy_iff.mpr hey, sInsert_self, hey, sInsert_self]
          · have hny : rectIdx i ⟨r₁ + c.val, by omega⟩ ≠ y := fun h => hey (hy_iff.mp h)
            rw [sInsert_ne _ hny, sInsert_ne _ hey]
            by_cases hex : rectIdx i c = xR
            · rw [hx_iff.mpr hex, sErase_self, hex, sErase_self]
            · have hnx : rectIdx i ⟨r₁ + c.val, by omega⟩ ≠ x := fun h => hex (hx_iff.mp h)
              rw [sErase_ne _ hnx, sErase_ne _ hex, rectProjRight_rectIdx]
        rwa [heqR]

def combineRectCircPerms {m r₁ r₂ : Nat}
    (p₁ : Fin m → Fin r₁ → Fin r₁)
    (p₂ : Fin m → Fin r₂ → Fin r₂) :
    Fin m → Fin (r₁ + r₂) → Fin (r₁ + r₂) :=
  fun i d =>
    if hd : d.val < r₂ then
      ⟨r₁ + (p₂ i ⟨d.val, hd⟩).val, by omega⟩
    else
      ⟨(p₁ i ⟨d.val - r₂, by have := d.isLt; omega⟩).val, by omega⟩

theorem hasCirculantDecomp_directSumRect {m r₁ r₂ : Nat}
    (h1 : r₁ > 0) (h2 : r₂ > 0) (hsum : r₁ + r₂ ≤ m)
    (M₁ : Matroid (m * r₁) r₁) (M₂ : Matroid (m * r₂) r₂)
    (hD1 : HasCirculantDecomp M₁) (hD2 : HasCirculantDecomp M₂) :
    HasCirculantDecomp (Matroid.directSumRect h1 h2 M₁ M₂) := by
  have hm : m > 0 := by omega
  obtain ⟨p₁, hp1, hb1⟩ := hD1
  obtain ⟨p₂, hp2, hb2⟩ := hD2
  let p := combineRectCircPerms p₁ p₂
  refine ⟨p, ?_, ?_⟩
  · intro i
    apply isBijective_of_inj_fin
    intro d₁ d₂ heq
    have hv := congrArg (fun z : Fin (r₁ + r₂) => z.val) heq
    dsimp only [p, combineRectCircPerms] at hv
    by_cases h1d : d₁.val < r₂ <;> by_cases h2d : d₂.val < r₂
    · simp only [h1d, h2d, dite_true] at hv
      have hpe : p₂ i ⟨d₁.val, h1d⟩ = p₂ i ⟨d₂.val, h2d⟩ := Fin.ext (by omega)
      have hval : d₁.val = d₂.val := congrArg (fun z : Fin r₂ => z.val) ((hp2 i).1 _ _ hpe)
      exact Fin.ext hval
    · simp only [h1d, h2d, dite_true, dite_false] at hv
      have := (p₁ i ⟨d₂.val - r₂, by have := d₂.isLt; omega⟩).isLt; omega
    · simp only [h1d, h2d, dite_true, dite_false] at hv
      have := (p₁ i ⟨d₁.val - r₂, by have := d₁.isLt; omega⟩).isLt; omega
    · simp only [h1d, h2d, dite_false] at hv
      have hpe : p₁ i ⟨d₁.val - r₂, by have := d₁.isLt; omega⟩ =
                 p₁ i ⟨d₂.val - r₂, by have := d₂.isLt; omega⟩ := Fin.ext hv
      have hsub : d₁.val - r₂ = d₂.val - r₂ := congrArg (fun z : Fin r₁ => z.val) ((hp1 i).1 _ _ hpe)
      exact Fin.ext (by omega)
  · intro j
    constructor
    · have heqL : rectProjLeft (circCol p j) = circCol p₁ (cycAdd hm j r₂) := by
        funext e
        let i : Fin m := ⟨e.val / r₁, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₁ ▸ e.isLt)⟩
        let c : Fin r₁ := ⟨e.val % r₁, Nat.mod_lt e.val h1⟩
        have he : e = rectIdx i c := rectIdx_decomp h1 e
        rw [he, rectProjLeft_rectIdx, circCol_rectIdx, circCol_rectIdx]
        have hstep := cycSub_cycAdd_step hm i j r₂ (by omega)
        have hd_lt := cycSub_lt hm i j
        by_cases hlt_sum : cycSub i j < r₁ + r₂
        · simp only [hlt_sum, dite_true, p, combineRectCircPerms]
          by_cases hlt2 : cycSub i j < r₂
          · simp only [hlt2, dite_true]
            have hstep_val : cycSub i (cycAdd hm j r₂) = cycSub i j + (m - r₂) := by
              rw [hstep, Nat.mod_eq_of_lt (by omega)]
            have hnot1 : ¬ (cycSub i (cycAdd hm j r₂) < r₁) := by omega
            simp only [hnot1, dite_false]
            apply beq_fin_false_of_ne
            intro h; have hv : r₁ + (p₂ i ⟨cycSub i j, hlt2⟩).val = c.val :=
              congrArg (fun z : Fin (r₁ + r₂) => z.val) h
            have hclt := c.isLt; omega
          · simp only [hlt2, dite_false]
            have hstep_val : cycSub i (cycAdd hm j r₂) = cycSub i j - r₂ := by
              have hsum' : cycSub i j + (m - r₂) = (cycSub i j - r₂) + m := by omega
              rw [hstep, hsum', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have hlt1 : cycSub i (cycAdd hm j r₂) < r₁ := by omega
            simp only [hlt1, dite_true]
            have hfin : (⟨cycSub i (cycAdd hm j r₂), hlt1⟩ : Fin r₁) = ⟨cycSub i j - r₂, by omega⟩ :=
              Fin.ext hstep_val
            rw [hfin]
            by_cases hpc : p₁ i ⟨cycSub i j - r₂, by omega⟩ = c
            · have heq_g : (⟨(p₁ i ⟨cycSub i j - r₂, by omega⟩).val, by omega⟩ : Fin (r₁ + r₂)) = ⟨c.val, by omega⟩ :=
                Fin.ext (congrArg (fun z : Fin r₁ => z.val) hpc)
              rw [heq_g, hpc]; simp
            · have hne_g : (⟨(p₁ i ⟨cycSub i j - r₂, by omega⟩).val, by omega⟩ : Fin (r₁ + r₂)) ≠ ⟨c.val, by omega⟩ :=
                fun h => hpc (Fin.ext (congrArg (fun z : Fin (r₁ + r₂) => z.val) h))
              rw [beq_fin_false_of_ne hne_g, beq_fin_false_of_ne hpc]
        · simp only [hlt_sum, dite_false]
          have hstep_val : cycSub i (cycAdd hm j r₂) = cycSub i j - r₂ := by
            have hsum' : cycSub i j + (m - r₂) = (cycSub i j - r₂) + m := by omega
            rw [hstep, hsum', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hnot1 : ¬ (cycSub i (cycAdd hm j r₂) < r₁) := by omega
          simp only [hnot1, dite_false]
      rw [heqL]; exact hb1 (cycAdd hm j r₂)
    · have heqR : rectProjRight (circCol p j) = circCol p₂ j := by
        funext e
        let i : Fin m := ⟨e.val / r₂, Nat.div_lt_of_lt_mul (Nat.mul_comm m r₂ ▸ e.isLt)⟩
        let c : Fin r₂ := ⟨e.val % r₂, Nat.mod_lt e.val h2⟩
        have he : e = rectIdx i c := rectIdx_decomp h2 e
        rw [he, rectProjRight_rectIdx, circCol_rectIdx, circCol_rectIdx]
        by_cases hlt2 : cycSub i j < r₂
        · have hlt_sum : cycSub i j < r₁ + r₂ := by omega
          simp only [hlt_sum, hlt2, dite_true, p, combineRectCircPerms]
          by_cases hpc : p₂ i ⟨cycSub i j, hlt2⟩ = c
          · have heq_g : (⟨r₁ + (p₂ i ⟨cycSub i j, hlt2⟩).val, by omega⟩ : Fin (r₁ + r₂)) = ⟨r₁ + c.val, by omega⟩ :=
              Fin.ext (by show r₁ + (p₂ i ⟨cycSub i j, hlt2⟩).val = r₁ + c.val; rw [congrArg (fun z : Fin r₂ => z.val) hpc])
            rw [heq_g, hpc]; simp
          · have hne_g : (⟨r₁ + (p₂ i ⟨cycSub i j, hlt2⟩).val, by omega⟩ : Fin (r₁ + r₂)) ≠ ⟨r₁ + c.val, by omega⟩ := by
              intro h
              have hv : r₁ + (p₂ i ⟨cycSub i j, hlt2⟩).val = r₁ + c.val := congrArg (fun z : Fin (r₁ + r₂) => z.val) h
              exact hpc (Fin.ext (by omega))
            rw [beq_fin_false_of_ne hne_g, beq_fin_false_of_ne hpc]
        · simp only [hlt2, dite_false]
          by_cases hlt_sum : cycSub i j < r₁ + r₂
          · simp only [hlt_sum, hlt2, dite_true, dite_false, p, combineRectCircPerms]
            apply beq_fin_false_of_ne
            intro h; have hv : (p₁ i ⟨cycSub i j - r₂, by omega⟩).val = r₁ + c.val :=
              congrArg (fun z : Fin (r₁ + r₂) => z.val) h
            have hlt := (p₁ i ⟨cycSub i j - r₂, by omega⟩).isLt; omega
          · simp only [hlt_sum, dite_false]
      rw [heqR]; exact hb2 j

theorem rota_of_hasCirculantDecomp {n : Nat} (hn : n > 0) (M : Matroid (n * n) n)
    (hD : HasCirculantDecomp M) :
    ∃ p : Fin n → Fin n → Fin n,
      (∀ i, IsBijective (p i)) ∧
      (∀ j, M.isBasis (colSubset p j)) := by
  obtain ⟨q, hq_bij, hq_bas⟩ := hD
  let p : Fin n → Fin n → Fin n := fun i j => q i ⟨cycSub i j, cycSub_lt hn i j⟩
  refine ⟨p, ?_, ?_⟩
  · intro i
    apply isBijective_of_inj_fin
    intro j₁ j₂ heq
    have hslot := (hq_bij i).1 _ _ heq
    exact cycSub_inj_right hn (congrArg Fin.val hslot)
  · intro j
    have heq : colSubset p j = circCol q j := by
      funext e
      let i : Fin n := ⟨e.val / n, Nat.div_lt_of_lt_mul e.isLt⟩
      let c : Fin n := ⟨e.val % n, Nat.mod_lt e.val hn⟩
      have he : e = gridIdx i c := gridIdx_decomp hn e
      have hre : gridIdx i c = rectIdx i c := rfl
      rw [he, colSubset_gridIdx, hre, circCol_rectIdx]
      simp only [cycSub_lt hn i j, dite_true, p]
    rw [heq]; exact hq_bas j

-- ============================================================================
-- SECTION 15: ARBITRARY UNEQUAL-RANK `C₁ ⊕ C₂` (`r₁, r₂ ≥ 1`)
-- ============================================================================

theorem hasCirculantDecomp_copaving_any_rank {m r : Nat} (hr : r ≥ 1) (hlo : r + 1 ≤ m)
    (C : Matroid (m * r) r) (hcop : C.isCopaving)
    (hrows : ∀ i : Fin m, C.isBasis (rectRowSubset i)) :
    HasCirculantDecomp C := by
  have hll : C.isLoopless := by
    intro e
    let i : Fin m := ⟨e.val / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ e.isLt)⟩
    let c : Fin r := ⟨e.val % r, Nat.mod_lt e.val (by omega)⟩
    have he : e = rectIdx i c := rectIdx_decomp (by omega) e
    exact ⟨rectRowSubset i, hrows i, by rw [he, rectRowSubset_rectIdx]; simp⟩
  by_cases h1 : r = 1
  · subst h1; exact rota_rank1_circulant (by omega) C hrows
  · by_cases h2 : r = 2
    · subst h2; exact rota_rank2_circulant (by omega) C hrows
    · exact rota_copaving_circulant_all_m (by omega) hlo C hcop hll

theorem rota_direct_sum_unequal_copaving {r₁ r₂ : Nat} (h1 : r₁ ≥ 1) (h2 : r₂ ≥ 1)
    (C₁ : Matroid ((r₁ + r₂) * r₁) r₁) (C₂ : Matroid ((r₁ + r₂) * r₂) r₂)
    (hcop1 : C₁.isCopaving) (hcop2 : C₂.isCopaving)
    (hrows1 : ∀ i : Fin (r₁ + r₂), C₁.isBasis (rectRowSubset i))
    (hrows2 : ∀ i : Fin (r₁ + r₂), C₂.isBasis (rectRowSubset i)) :
    ∃ p : Fin (r₁ + r₂) → Fin (r₁ + r₂) → Fin (r₁ + r₂),
      (∀ i, IsBijective (p i)) ∧
      (∀ j, (Matroid.directSumGrid (by omega) (by omega) C₁ C₂).isBasis (colSubset p j)) := by
  have hD1 := hasCirculantDecomp_copaving_any_rank h1 (by omega) C₁ hcop1 hrows1
  have hD2 := hasCirculantDecomp_copaving_any_rank h2 (by omega) C₂ hcop2 hrows2
  have hD := hasCirculantDecomp_directSumRect (by omega) (by omega) (Nat.le_refl _) C₁ C₂ hD1 hD2
  obtain ⟨p, hbij, hbas⟩ := rota_of_hasCirculantDecomp (by omega) (Matroid.directSumRect (by omega) (by omega) C₁ C₂) hD
  refine ⟨p, hbij, fun j => ?_⟩
  exact hbas j

-- ============================================================================
-- SECTION 16: ARBITRARY FINITE MULTI-SUMMAND DIRECT SUMS (`M₁ ⊕ M₂ ⊕ ... ⊕ M_k`)
-- ============================================================================

inductive CircSummand (m : Nat) : (r : Nat) → Matroid (m * r) r → Type where
  | transversal {r : Nat} (hr : 1 ≤ r) (hrm : r ≤ m) (T : Matroid (m * r) r)
      (ht : T.isTransversal) (hrows : ∀ i : Fin m, T.isBasis (rectRowSubset i)) :
      CircSummand m r T
  | rank1 (hm : 1 ≤ m) (M : Matroid (m * 1) 1)
      (hrows : ∀ i : Fin m, M.isBasis (rectRowSubset i)) :
      CircSummand m 1 M
  | rank2 (hm : 2 ≤ m) (M : Matroid (m * 2) 2)
      (hrows : ∀ i : Fin m, M.isBasis (rectRowSubset i)) :
      CircSummand m 2 M
  | copaving {r : Nat} (hr : r ≥ 3) (hlo : r + 1 ≤ m) (C : Matroid (m * r) r)
      (hcop : C.isCopaving) (hll : C.isLoopless) :
      CircSummand m r C
  | directSum {r₁ r₂ : Nat} (h1 : r₁ > 0) (h2 : r₂ > 0) (hsum : r₁ + r₂ ≤ m)
      {M₁ : Matroid (m * r₁) r₁} {M₂ : Matroid (m * r₂) r₂}
      (s₁ : CircSummand m r₁ M₁) (s₂ : CircSummand m r₂ M₂) :
      CircSummand m (r₁ + r₂) (Matroid.directSumRect h1 h2 M₁ M₂)

theorem CircSummand.hasCirculantDecomp {m r : Nat} {M : Matroid (m * r) r}
    (s : CircSummand m r M) : HasCirculantDecomp M := by
  induction s with
  | transversal hr hrm T ht hrows =>
    obtain ⟨p, hbij, hbas⟩ := rota_transversal_circulant hr hrm T ht hrows 0
    refine ⟨p, hbij, fun j => ?_⟩
    have h0 := hbas j
    rwa [cycAdd_zero] at h0
  | rank1 hm M hrows =>
    exact rota_rank1_circulant hm M hrows
  | rank2 hm M hrows =>
    exact rota_rank2_circulant hm M hrows
  | copaving hr hlo C hcop hll =>
    exact rota_copaving_circulant_all_m hr hlo C hcop hll
  | directSum h1 h2 hsum _ _ ih1 ih2 =>
    exact hasCirculantDecomp_directSumRect h1 h2 hsum _ _ ih1 ih2

theorem rota_direct_sum_multi {n : Nat} (hn : n > 0) {M : Matroid (n * n) n}
    (s : CircSummand n n M) :
    ∃ p : Fin n → Fin n → Fin n,
      (∀ i, IsBijective (p i)) ∧
      (∀ j, M.isBasis (colSubset p j)) :=
  rota_of_hasCirculantDecomp hn M s.hasCirculantDecomp

end RotaMultiDirectSums

#print axioms RotaMultiDirectSums.exists_perm_avoiding_option
#print axioms RotaMultiDirectSums.copaving_unique_dep_ext
#print axioms RotaMultiDirectSums.rota_copaving_circulant_ge_2r
#print axioms RotaMultiDirectSums.rota_copaving_circulant_all_m
#print axioms RotaMultiDirectSums.rota_rank1_circulant
#print axioms RotaMultiDirectSums.rota_rank2_circulant
#print axioms RotaMultiDirectSums.hasCirculantDecomp_directSumRect
#print axioms RotaMultiDirectSums.rota_direct_sum_unequal_copaving
#print axioms RotaMultiDirectSums.CircSummand.hasCirculantDecomp
#print axioms RotaMultiDirectSums.rota_direct_sum_multi
