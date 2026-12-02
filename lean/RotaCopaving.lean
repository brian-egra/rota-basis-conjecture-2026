/-
  RotaCopaving.lean
  Standalone Lean 4.35.0 formalization (zero external dependencies, zero sorry,
  zero native_decide, standard axioms only) of:

  THEOREM 1b (`rota_multi_copaving`):
    For all n ≥ 3 and any n loopless copaving matroids M_0, ..., M_{n-1} of rank n
    on E = Fin n × Fin n, there exists an arrangement of the n rows whose j-th
    column is a basis of M_j for every j. (Exact dual of Geelen–Humphries 2006!)

  THEOREM 1a (`rota_copaving_all_n`):
    For all n ≥ 1 and any copaving matroid M of rank n on E = Fin n × Fin n
    whose n rows are bases of M, Rota's Basis Conjecture holds for M.

  THEOREM 1c (`rota_multi_copaving_n2_sharp`):
    Sharpness at n = 2: there exist two loopless copaving rank-2 matroids
    M_0, M_1 on Fin 2 × Fin 2 admitting no Rota decomposition.
-/

namespace RotaCopaving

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
-- SECTION 6: ROW SPECIFICATIONS, HAMMING PACKING, AND MAIN COPAVING THEOREMS
-- ============================================================================

abbrev RowSpec (n : Nat) := Fin n → Option (Fin n)

def specToSub {n : Nat} (s : RowSpec n) : Subset (n * n) :=
  fun e =>
    if h : n > 0 then
      let r : Fin n := ⟨e.val / n, Nat.div_lt_of_lt_mul e.isLt⟩
      let c : Fin n := ⟨e.val % n, Nat.mod_lt e.val h⟩
      match s r with
      | none => false
      | some v => v == c
    else false

theorem specToSub_gridIdx {n : Nat} (s : RowSpec n) (r c : Fin n) :
    specToSub s (gridIdx r c) = match s r with | none => false | some v => v == c := by
  have hn : n > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hdiv : (r.val * n + c.val) / n = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  have hmod : (r.val * n + c.val) % n = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  simp only [specToSub, gridIdx, hn, dite_true]
  have hr : (⟨(r.val * n + c.val) / n, Nat.div_lt_of_lt_mul (gridIdx r c).isLt⟩ : Fin n) = r :=
    Fin.ext hdiv
  have hc : (⟨(r.val * n + c.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = c :=
    Fin.ext hmod
  simp only [hr, hc]

def specCard {n : Nat} (s : RowSpec n) : Nat :=
  ((List.finRange n).filter (fun r => (s r).isSome)).length

theorem subCard_specToSub {n : Nat} (s : RowSpec n) :
    subCard (specToSub s) = specCard s := by
  cases n with
  | zero => simp [subCard, specCard, List.finRange]
  | succ m =>
    have hn : m + 1 > 0 := Nat.succ_pos m
    let l := (List.finRange ((m + 1) * (m + 1))).filter (specToSub s)
    let rsome := (List.finRange (m + 1)).filter (fun r => (s r).isSome)
    let img := rsome.map (fun r => match s r with | none => gridIdx r ⟨0, hn⟩ | some v => gridIdx r v)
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
          exact (gridIdx_inj hab).1)
    have hsub1 : ∀ x ∈ l, x ∈ img := by
      intro x hx
      have hsp := (List.mem_filter.mp hx).2
      let r : Fin (m + 1) := ⟨x.val / (m + 1), Nat.div_lt_of_lt_mul x.isLt⟩
      let c : Fin (m + 1) := ⟨x.val % (m + 1), Nat.mod_lt x.val hn⟩
      have hx_eq : x = gridIdx r c := gridIdx_decomp hn x
      rw [hx_eq, specToSub_gridIdx] at hsp
      cases hsr : s r with
      | none => simp [hsr] at hsp
      | some v =>
        simp only [hsr] at hsp
        have hvc : v = c := (beq_fin_eq v c).mp hsp
        rw [hx_eq, ← hvc]
        refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨List.mem_finRange r, by simp [hsr]⟩, ?_⟩
        simp [hsr]
    have hsub2 : ∀ x ∈ img, x ∈ l := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hsr_some := (List.mem_filter.mp hr).2
      cases hsr : s r with
      | none => simp [hsr] at hsr_some
      | some v =>
        refine List.mem_filter.mpr ⟨List.mem_finRange _, ?_⟩
        simp only [hsr, specToSub_gridIdx]; simp
    have hle1 := nodup_length_le_of_subset l img hnd_l hsub1
    have hle2 := nodup_length_le_of_subset img l hnd_img hsub2
    have himg : img.length = rsome.length := List.length_map ..
    show l.length = rsome.length
    omega

theorem specToSub_inj {n : Nat} {s₁ s₂ : RowSpec n} (h : specToSub s₁ = specToSub s₂) :
    s₁ = s₂ := by
  funext r
  cases h1 : s₁ r with
  | none =>
    cases h2 : s₂ r with
    | none => rfl
    | some v =>
      have hv := congrFun h (gridIdx r v)
      simp [specToSub_gridIdx, h1, h2] at hv
  | some v₁ =>
    have hv := congrFun h (gridIdx r v₁)
    simp only [specToSub_gridIdx, h1, beq_self_eq_true] at hv
    cases h2 : s₂ r with
    | none => simp [h2] at hv
    | some v₂ =>
      simp only [h2] at hv
      have heq : v₂ = v₁ := (beq_fin_eq v₂ v₁).mp hv.symm
      rw [heq]

-- Every subset of a column is of the form `specToSub s`!
theorem exists_spec_of_sub_col {n : Nat} {p : Fin n → Fin n → Fin n} {j : Fin n}
    {C : Subset (n * n)} (hsub : isSub C (colSubset p j)) :
    ∃ s : RowSpec n, specToSub s = C := by
  let s : RowSpec n := fun r => if C (gridIdx r (p r j)) then some (p r j) else none
  refine ⟨s, ?_⟩
  funext e
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
    have hn : m + 1 > 0 := Nat.succ_pos m
    let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
    let c : Fin (m + 1) := ⟨e.val % (m + 1), Nat.mod_lt e.val hn⟩
    have he : e = gridIdx r c := gridIdx_decomp hn e
    rw [he, specToSub_gridIdx]
    dsimp only [s]
    cases hcr : C (gridIdx r (p r j))
    · simp only [Bool.false_eq_true, ite_false]
      cases hcc : C (gridIdx r c)
      · rfl
      · exfalso
        have hcol := hsub (gridIdx r c) hcc
        rw [colSubset_gridIdx] at hcol
        have hpc : p r j = c := (beq_fin_eq ..).mp hcol
        rw [hpc, hcc] at hcr; cases hcr
    · simp only [ite_true]
      by_cases hpc : p r j = c
      · rw [← hpc]; simp [hcr]
      · simp only [beq_fin_false_of_ne hpc]
        cases hcc : C (gridIdx r c)
        · rfl
        · exfalso
          have hcol := hsub (gridIdx r c) hcc
          rw [colSubset_gridIdx] at hcol
          exact hpc ((beq_fin_eq ..).mp hcol)

theorem isSub_spec_col_iff {n : Nat} (s : RowSpec n) (p : Fin n → Fin n → Fin n) (j : Fin n) :
    isSub (specToSub s) (colSubset p j) ↔
    (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v) = true := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h r
    cases hsr : s r with
    | none => rfl
    | some v =>
      have h1 : specToSub s (gridIdx r v) = true := by simp [specToSub_gridIdx, hsr]
      have h2 := h (gridIdx r v) h1
      rwa [colSubset_gridIdx] at h2
  · intro h e he
    cases n with
    | zero => exact Fin.elim0 j
    | succ m =>
      have hn : m + 1 > 0 := Nat.succ_pos m
      let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
      let c : Fin (m + 1) := ⟨e.val % (m + 1), Nat.mod_lt e.val hn⟩
      have hde : e = gridIdx r c := gridIdx_decomp hn e
      rw [hde, specToSub_gridIdx] at he
      rw [hde, colSubset_gridIdx]
      cases hsr : s r with
      | none => simp [hsr] at he
      | some v =>
        simp only [hsr] at he
        have hvc : v = c := (beq_fin_eq v c).mp he
        have hr := h r
        simp only [hsr] at hr
        rwa [← hvc]

-- All `RowSpec n` as a finite Nodup list!
def allOpts (n : Nat) : List (Option (Fin n)) :=
  none :: (List.finRange n).map some

theorem allOpts_nodup (n : Nat) : (allOpts n).Nodup := by
  rw [allOpts, List.nodup_cons]
  refine ⟨by simp, nodup_map_of_inj (List.nodup_finRange n) (fun _ _ _ _ h => Option.some.inj h)⟩

theorem allOpts_complete {n : Nat} (o : Option (Fin n)) : o ∈ allOpts n := by
  cases o with
  | none => exact List.mem_cons_self ..
  | some v => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

def allSpecs (n : Nat) : List (RowSpec n) :=
  allMaps (allOpts n) n

theorem allSpecs_nodup (n : Nat) : (allSpecs n).Nodup :=
  allMaps_nodup (allOpts n) (allOpts_nodup n) n

theorem allSpecs_complete {n : Nat} (s : RowSpec n) : s ∈ allSpecs n :=
  allMaps_complete (allOpts n) allOpts_complete n s

-- All `n`-row permutation arrangements `Fin n → (Fin n → Fin n)`!
def allArrs (n : Nat) : List (Fin n → Fin n → Fin n) :=
  allMaps (allPerms n) n

theorem allArrs_length {n : Nat} (hn : n > 0) :
    (allArrs n).length = n ^ n * (permSlotCount n hn) ^ n := by
  rw [allArrs, allMaps_length, allPerms_length_eq_mul hn, Nat.mul_pow]

-- Exact count of arrangements p ∈ allArrs n containing spec `s` in column `j`!
theorem count_arrs_matching_spec {n : Nat} (hn : n > 0) (s : RowSpec n) (j : Fin n) :
    ((allArrs n).filter (fun p =>
      (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v))).length =
    n ^ (n - specCard s) * (permSlotCount n hn) ^ n := by
  let cond : Fin n → (Fin n → Fin n) → Bool :=
    fun r π => match s r with | none => true | some v => π j == v
  have hcnt := count_allMaps_filter (allPerms n) n cond
  change ((allMaps (allPerms n) n).filter (fun p => (List.finRange n).all (fun r => cond r (p r)))).length = _
  rw [hcnt]
  have hmap : (List.finRange n).map (fun r => ((allPerms n).filter (cond r)).length) =
      (List.finRange n).map (fun r => if (s r).isSome then permSlotCount n hn else (allPerms n).length) := by
    apply List.map_congr_left
    intro r _
    cases hsr : s r with
    | none =>
      have htr : (allPerms n).filter (cond r) = allPerms n := by
        have h1 : (allPerms n).filter (cond r) = (allPerms n).filter (fun _ => true) :=
          list_filter_eq_of_pointwise _ _ _ (fun _ _ => by simp [cond, hsr])
        rw [h1]; simp
      simp [htr]
    | some v =>
      have heq : (allPerms n).filter (cond r) = (allPerms n).filter (fun π => π j == v) :=
        list_filter_eq_of_pointwise _ _ _ (fun _ _ => by simp [cond, hsr])
      simp [heq, perm_slot_count_eq hn j v]
  rw [hmap, foldl_mul_if, allPerms_length_eq_mul hn, Nat.mul_pow]
  have hcompl := list_filter_compl_add (List.finRange n) (fun r => (s r).isSome)
  rw [List.length_finRange] at hcompl
  have hmiss : ((List.finRange n).filter (fun r => !(s r).isSome)).length = n - specCard s := by
    simp only [specCard] at *; omega
  rw [hmiss]
  have hpow : (permSlotCount n hn) ^ ((List.finRange n).filter (fun r => (s r).isSome)).length *
      (n ^ (n - specCard s) * (permSlotCount n hn) ^ (n - specCard s)) =
      n ^ (n - specCard s) * (permSlotCount n hn) ^ n := by
    have hadd : ((List.finRange n).filter (fun r => (s r).isSome)).length + (n - specCard s) = n := by
      simp only [specCard] at *; omega
    rw [Nat.mul_left_comm, ← Nat.pow_add, hadd]
  exact hpow

-- ============================================================================
-- SECTION 7: HAMMING-PACKING INJECTION IN `Fin (n - 1) → Fin n` (n ≥ 3)
-- ============================================================================

-- For m + 1 = n (with n ≥ 3, i.e. m ≥ 2), define the block of tuples `t : Fin m → Fin (m + 1)`
-- associated with a partial rainbow circuit `s : RowSpec (m + 1)`!
--
-- Case 1 (`s 0 = some v₀`):
--   `specBlock s` = all tuples `t : Fin m → Fin (m + 1)` matching `s` on rows `1..m`.
--   Exact size = `n ^ (n - specCard s)`.
-- Case 2 (`s 0 = none`):
--   Since `specCard s ≥ 2`, let `r₁ < r₂ : Fin m` be the FIRST TWO rows in `0..m-1` where `s (r.succ)` is `some`!
--   `specBlock s` = all `t` matching `s` on all `r ≠ r₁` (m + 1 choices at `r₁`),
--                   UNION all `t` matching `s` on all `r ≠ r₂` and having `t r₂ = nextVal (s r₂.succ)` (1 more copy!).
--   Exact size = `(n + 1) * n ^ (n - 1 - specCard s) > n ^ (n - specCard s)`!
--
-- Key geometric property: for ANY `t ∈ specBlock s`, `t` disagrees with `s` on AT MOST ONE row of `1..m`
-- (and on ZERO rows of `1..m` when `s 0 = some v₀`)!

def nextFin {n : Nat} (hn : n ≥ 2) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (by omega)⟩

theorem nextFin_ne {n : Nat} (hn : n ≥ 2) (x : Fin n) : nextFin hn x ≠ x := by
  intro heq
  have hv : (x.val + 1) % n = x.val := congrArg Fin.val heq
  have hx := x.isLt
  by_cases hlast : x.val + 1 = n
  · rw [hlast, Nat.mod_self] at hv; omega
  · have hlt : x.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv; omega

def tailMatch {m : Nat} (s : RowSpec (m + 1)) (t : Fin m → Fin (m + 1)) : Bool :=
  (List.finRange m).all (fun r => match s r.succ with | none => true | some v => t r == v)

def tailMatchSkip {m : Nat} (s : RowSpec (m + 1)) (skip : Fin m) (t : Fin m → Fin (m + 1)) : Bool :=
  (List.finRange m).all (fun r =>
    if r == skip then true
    else match s r.succ with | none => true | some v => t r == v)

def tailMatchFlip {m : Nat} (hm : m + 1 ≥ 2) (s : RowSpec (m + 1)) (flip : Fin m)
    (t : Fin m → Fin (m + 1)) : Bool :=
  (List.finRange m).all (fun r =>
    match s r.succ with
    | none => true
    | some v => if r == flip then t r == nextFin hm v else t r == v)

-- Extract the first two rows in `Fin m` where `s r.succ` is `some` (when `s 0 = none` and `specCard s ≥ 2`)
def someTailRows {m : Nat} (s : RowSpec (m + 1)) : List (Fin m) :=
  (List.finRange m).filter (fun r => (s r.succ).isSome)

theorem someTailRows_length_of_none {m : Nat} (s : RowSpec (m + 1))
    (h0 : s ⟨0, Nat.succ_pos m⟩ = none) :
    (someTailRows s).length = specCard s := by
  have hfin : List.finRange (m + 1) = ⟨0, Nat.succ_pos m⟩ :: (List.finRange m).map Fin.succ :=
    List.finRange_succ
  simp only [specCard, hfin, List.filter_cons, h0, Option.isSome_none, Bool.false_eq_true, ite_false,
    List.filter_map, List.length_map]
  rfl

theorem someTailRows_length_of_some {m : Nat} (s : RowSpec (m + 1)) {v₀ : Fin (m + 1)}
    (h0 : s ⟨0, Nat.succ_pos m⟩ = some v₀) :
    (someTailRows s).length + 1 = specCard s := by
  have hfin : List.finRange (m + 1) = ⟨0, Nat.succ_pos m⟩ :: (List.finRange m).map Fin.succ :=
    List.finRange_succ
  simp only [specCard, hfin, List.filter_cons, h0, Option.isSome_some, ite_true, List.length_cons,
    List.filter_map, List.length_map]
  rfl

def blockPred {m : Nat} (hm : m + 1 ≥ 2) (s : RowSpec (m + 1)) (t : Fin m → Fin (m + 1)) : Bool :=
  match s ⟨0, Nat.succ_pos m⟩ with
  | some _ => tailMatch s t
  | none =>
    match someTailRows s with
    | r₁ :: r₂ :: _ => tailMatchSkip s r₁ t || tailMatchFlip hm s r₂ t
    | _ => false

-- Exact block sizes using `count_allMaps_filter`!
theorem count_tailMatch {m : Nat} (s : RowSpec (m + 1)) :
    ((allFuncs m (m + 1)).filter (tailMatch s)).length =
      (m + 1) ^ (m - (someTailRows s).length) := by
  let cond : Fin m → Fin (m + 1) → Bool :=
    fun r x => match s r.succ with | none => true | some v => x == v
  have h := count_allMaps_filter (List.finRange (m + 1)) m cond
  change ((allMaps (List.finRange (m + 1)) m).filter (fun t => (List.finRange m).all (fun r => cond r (t r)))).length = _
  rw [h]
  have hmap : (List.finRange m).map (fun r => ((List.finRange (m + 1)).filter (cond r)).length) =
      (List.finRange m).map (fun r => if (s r.succ).isSome then 1 else m + 1) := by
    apply List.map_congr_left
    intro r _
    cases hsr : s r.succ with
    | none =>
      have hf : (List.finRange (m + 1)).filter (cond r) = List.finRange (m + 1) := by
        rw [list_filter_eq_of_pointwise _ _ (fun _ => true) (fun _ _ => by simp [cond, hsr])]; simp
      simp [hf]
    | some v =>
      have hf : ((List.finRange (m + 1)).filter (cond r)).length = 1 := by
        have h1 : (List.finRange (m + 1)).filter (cond r) = (List.finRange (m + 1)).filter (sInsert (sEmpty (m + 1)) v) :=
          list_filter_eq_of_pointwise _ _ _ (fun x _ => by
            simp only [cond, hsr, sInsert, sEmpty]
            cases (x == v) <;> simp)
        rw [h1, list_filter_single_nodup (List.finRange (m + 1)) (List.nodup_finRange _) v (List.mem_finRange v) _ rfl]
        have h0 : ((List.finRange (m + 1)).filter (sEmpty (m + 1))).length = 0 :=
          (subCard_eq_zero_iff (sEmpty (m + 1))).mpr (fun _ => rfl)
        omega
      simp [hf]
  rw [hmap, foldl_mul_if, Nat.one_pow, Nat.one_mul]
  have hcompl := list_filter_compl_add (List.finRange m) (fun r => (s r.succ).isSome)
  rw [List.length_finRange] at hcompl
  have heq : ((List.finRange m).filter (fun r => !(s r.succ).isSome)).length = m - (someTailRows s).length := by
    simp only [someTailRows] at *; omega
  rw [heq]

theorem count_tailMatchSkip {m : Nat} (s : RowSpec (m + 1)) (r₁ : Fin m)
    (hr₁ : (s r₁.succ).isSome = true) :
    ((allFuncs m (m + 1)).filter (tailMatchSkip s r₁)).length =
      (m + 1) ^ (m + 1 - (someTailRows s).length) := by
  let s' : RowSpec (m + 1) := fun r => if r == r₁.succ then none else s r
  have hsame : (allFuncs m (m + 1)).filter (tailMatchSkip s r₁) = (allFuncs m (m + 1)).filter (tailMatch s') := by
    apply list_filter_eq_of_pointwise
    intro t _
    simp only [tailMatchSkip, tailMatch]
    apply congrArg (fun g => (List.finRange m).all g)
    funext r
    by_cases hrr : r = r₁
    · subst hrr; simp only [s', beq_self_eq_true, ite_true]
    · have hne : r.succ ≠ r₁.succ := fun h => hrr (Fin.ext (by
        have := congrArg Fin.val h; simp [Fin.succ] at this; omega))
      simp only [s', beq_fin_false_of_ne hrr, beq_fin_false_of_ne hne, Bool.false_eq_true, ite_false]
  rw [hsame, count_tailMatch s']
  have hcard : (someTailRows s').length + 1 = (someTailRows s).length := by
    have h1 : (someTailRows s') = (List.finRange m).filter (sErase (fun r => (s r.succ).isSome) r₁) := by
      apply list_filter_eq_of_pointwise
      intro r _
      by_cases hrr : r = r₁
      · subst hrr; simp only [s', sErase, beq_self_eq_true, ite_true, Option.isSome_none]
      · have hne : r.succ ≠ r₁.succ := fun h => hrr (Fin.ext (by
          have := congrArg Fin.val h; simp [Fin.succ] at this; omega))
        simp only [s', sErase, beq_fin_false_of_ne hrr, beq_fin_false_of_ne hne, Bool.false_eq_true, ite_false]
    rw [h1]
    exact list_filter_erase_nodup (List.finRange m) (List.nodup_finRange m) r₁ (List.mem_finRange r₁) _ hr₁
  have hle : (someTailRows s).length ≤ m := by
    have := List.length_filter_le (fun r : Fin m => (s r.succ).isSome) (List.finRange m)
    rw [List.length_finRange] at this; exact this
  have hpos : 0 < (someTailRows s).length := by
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_finRange r₁, hr₁⟩)
  have hexp : m - (someTailRows s').length = m + 1 - (someTailRows s).length := by omega
  rw [hexp]

theorem count_tailMatchFlip {m : Nat} (hm : m + 1 ≥ 2) (s : RowSpec (m + 1)) (r₂ : Fin m) :
    ((allFuncs m (m + 1)).filter (tailMatchFlip hm s r₂)).length =
      (m + 1) ^ (m - (someTailRows s).length) := by
  let s' : RowSpec (m + 1) := fun r =>
    if r == r₂.succ then
      match s r with | none => none | some v => some (nextFin hm v)
    else s r
  have hsame : (allFuncs m (m + 1)).filter (tailMatchFlip hm s r₂) = (allFuncs m (m + 1)).filter (tailMatch s') := by
    apply list_filter_eq_of_pointwise
    intro t _
    simp only [tailMatchFlip, tailMatch]
    apply congrArg (fun g => (List.finRange m).all g)
    funext r
    by_cases hrr : r = r₂
    · subst hrr; cases hsr : s r.succ <;> simp only [s', hsr, beq_self_eq_true, ite_true]
    · have hne : r.succ ≠ r₂.succ := fun h => hrr (Fin.ext (by
        have := congrArg Fin.val h; simp [Fin.succ] at this; omega))
      cases hsr : s r.succ <;>
        simp only [s', hsr, beq_fin_false_of_ne hrr, beq_fin_false_of_ne hne, Bool.false_eq_true, ite_false]
  rw [hsame, count_tailMatch s']
  have hcard : someTailRows s' = someTailRows s := by
    apply list_filter_eq_of_pointwise
    intro r _
    by_cases hrr : r = r₂
    · subst hrr; cases hsr : s r.succ <;> simp only [s', hsr, beq_self_eq_true, ite_true, Option.isSome_none, Option.isSome_some]
    · have hne : r.succ ≠ r₂.succ := fun h => hrr (Fin.ext (by
        have := congrArg Fin.val h; simp [Fin.succ] at this; omega))
      simp only [s', beq_fin_false_of_ne hne, Bool.false_eq_true, ite_false]
  rw [hcard]

theorem blockPred_card_some {m : Nat} (hm : m + 1 ≥ 2) (s : RowSpec (m + 1)) {v₀ : Fin (m + 1)}
    (h0 : s ⟨0, Nat.succ_pos m⟩ = some v₀) :
    ((allFuncs m (m + 1)).filter (blockPred hm s)).length =
      (m + 1) ^ (m + 1 - specCard s) := by
  have h1 : (allFuncs m (m + 1)).filter (blockPred hm s) = (allFuncs m (m + 1)).filter (tailMatch s) :=
    list_filter_eq_of_pointwise _ _ _ (fun t _ => by simp only [blockPred, h0])
  rw [h1, count_tailMatch]
  have hc := someTailRows_length_of_some s h0
  have hexp : m - (someTailRows s).length = m + 1 - specCard s := by omega
  rw [hexp]

theorem blockPred_card_none_gt {m : Nat} (hm : m + 1 ≥ 2) (s : RowSpec (m + 1))
    (h0 : s ⟨0, Nat.succ_pos m⟩ = none) (hge : 2 ≤ specCard s) :
    (m + 1) ^ (m + 1 - specCard s) < ((allFuncs m (m + 1)).filter (blockPred hm s)).length := by
  have hlen := someTailRows_length_of_none s h0
  cases hrows : someTailRows s with
  | nil => rw [hrows] at hlen; simp at hlen; omega
  | cons r₁ rest =>
    cases rest with
    | nil => rw [hrows] at hlen; simp at hlen; omega
    | cons r₂ tail =>
      have hnd : (r₁ :: r₂ :: tail).Nodup := hrows ▸ (List.nodup_finRange m).filter _
      have hr12 : r₁ ≠ r₂ := by
        have ⟨hnot, _⟩ := List.nodup_cons.mp hnd
        exact fun h => hnot (h ▸ List.mem_cons_self ..)
      have hr1_mem : r₁ ∈ someTailRows s := by rw [hrows]; exact List.mem_cons_self ..
      have hr2_mem : r₂ ∈ someTailRows s := by rw [hrows]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      have hr1_some : (s r₁.succ).isSome = true := (List.mem_filter.mp hr1_mem).2
      have hr2_some : (s r₂.succ).isSome = true := (List.mem_filter.mp hr2_mem).2
      have h1 : (allFuncs m (m + 1)).filter (blockPred hm s) =
          (allFuncs m (m + 1)).filter (fun t => tailMatchSkip s r₁ t || tailMatchFlip hm s r₂ t) :=
        list_filter_eq_of_pointwise _ _ _ (fun t _ => by simp only [blockPred, h0, hrows])
      rw [h1]
      have hdisj : ((allFuncs m (m + 1)).filter (fun t => tailMatchSkip s r₁ t && tailMatchFlip hm s r₂ t)).length = 0 := by
        cases hf : (allFuncs m (m + 1)).filter (fun t => tailMatchSkip s r₁ t && tailMatchFlip hm s r₂ t) with
        | nil => rfl
        | cons t _ =>
          exfalso
          have ht : t ∈ (allFuncs m (m + 1)).filter (fun t => tailMatchSkip s r₁ t && tailMatchFlip hm s r₂ t) := by
            rw [hf]; exact List.mem_cons_self ..
          have ⟨hsk, hfl⟩ := Bool.and_eq_true .. |>.mp (List.mem_filter.mp ht).2
          have hsk2 := (List.all_eq_true.mp hsk) r₂ (List.mem_finRange r₂)
          have hfl2 := (List.all_eq_true.mp hfl) r₂ (List.mem_finRange r₂)
          simp only [beq_fin_false_of_ne (Ne.symm hr12), Bool.false_eq_true, ite_false] at hsk2
          cases hsr2 : s r₂.succ with
          | none => simp [hsr2] at hr2_some
          | some v₂ =>
            simp only [hsr2] at hsk2 hfl2
            simp only [beq_self_eq_true, ite_true] at hfl2
            have e1 : t r₂ = v₂ := (beq_fin_eq ..).mp hsk2
            have e2 : t r₂ = nextFin hm v₂ := (beq_fin_eq ..).mp hfl2
            exact nextFin_ne hm v₂ (e2.symm.trans e1)
      have hui := list_filter_union_inter (allFuncs m (m + 1)) (tailMatchSkip s r₁) (tailMatchFlip hm s r₂)
      rw [hdisj, Nat.add_zero, count_tailMatchSkip s r₁ hr1_some, count_tailMatchFlip hm s r₂, hlen] at hui
      have hpos : 0 < (m + 1) ^ (m - specCard s) := Nat.pow_pos (Nat.succ_pos m)
      omega

def tupleSub {m : Nat} (v₀ : Fin (m + 1)) (t : Fin m → Fin (m + 1)) : Subset ((m + 1) * (m + 1)) :=
  colSubset (fun r _ => consFin v₀ t r) ⟨0, Nat.succ_pos m⟩

theorem subCard_tupleSub {m : Nat} (v₀ : Fin (m + 1)) (t : Fin m → Fin (m + 1)) :
    subCard (tupleSub v₀ t) = m + 1 :=
  subCard_colSubset _ _

theorem tupleSub_gridIdx_zero {m : Nat} (v₀ : Fin (m + 1)) (t : Fin m → Fin (m + 1)) (c : Fin (m + 1)) :
    tupleSub v₀ t (gridIdx ⟨0, Nat.succ_pos m⟩ c) = (v₀ == c) := by
  simp only [tupleSub, colSubset_gridIdx, consFin_zero_mk]

theorem tupleSub_gridIdx_succ {m : Nat} (v₀ : Fin (m + 1)) (t : Fin m → Fin (m + 1))
    (r : Fin m) (c : Fin (m + 1)) :
    tupleSub v₀ t (gridIdx r.succ c) = (t r == c) := by
  simp only [tupleSub, colSubset_gridIdx, consFin_succ]

-- Key geometric bound: if `blockPred hm s t = true`:
--  - when `s 0 = some v₀`: `specToSub s ⊆ tupleSub v₀ t` (0 elements outside!)
--  - when `s 0 = none`:    `specToSub s` has AT MOST 1 element outside `tupleSub v₀ t` (for ANY `v₀`!)!
theorem spec_minus_tupleSub_of_blockPred {m : Nat} (hm : m + 1 ≥ 2) (s : RowSpec (m + 1))
    (t : Fin m → Fin (m + 1)) (hblk : blockPred hm s t = true) :
    (∀ v₀, s ⟨0, Nat.succ_pos m⟩ = some v₀ → isSub (specToSub s) (tupleSub v₀ t)) ∧
    (s ⟨0, Nat.succ_pos m⟩ = none → ∀ v₀, ∃ e : Fin ((m + 1) * (m + 1)),
      isSub (specToSub s) (sInsert (tupleSub v₀ t) e)) := by
  constructor
  · intro v₀ h0 e he
    have hn : m + 1 > 0 := Nat.succ_pos m
    let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
    let c : Fin (m + 1) := ⟨e.val % (m + 1), Nat.mod_lt e.val hn⟩
    have hde : e = gridIdx r c := gridIdx_decomp hn e
    rw [hde, specToSub_gridIdx] at he
    rw [hde]
    cases hr : r.val with
    | zero =>
      have hr0 : r = ⟨0, hn⟩ := Fin.ext hr
      rw [hr0] at he ⊢
      rw [h0] at he
      rw [tupleSub_gridIdx_zero]
      exact he
    | succ k =>
      have hk : k < m := by have := r.isLt; omega
      have hrs : r = (⟨k, hk⟩ : Fin m).succ := Fin.ext (by simp [Fin.succ, hr])
      rw [hrs] at he ⊢
      rw [tupleSub_gridIdx_succ]
      simp only [blockPred, h0] at hblk
      have hmt := (List.all_eq_true.mp hblk) ⟨k, hk⟩ (List.mem_finRange _)
      cases hsk : s (⟨k, hk⟩ : Fin m).succ with
      | none => rw [hsk] at he; cases he
      | some v =>
        simp only [hsk] at he hmt
        have hvc : v = c := (beq_fin_eq ..).mp he
        rwa [← hvc]
  · intro h0 v₀
    simp only [blockPred, h0] at hblk
    cases hrows : someTailRows s with
    | nil => simp [hrows] at hblk
    | cons r₁ rest =>
      cases rest with
      | nil => simp [hrows] at hblk
      | cons r₂ tail =>
        simp only [hrows, Bool.or_eq_true] at hblk
        have hn : m + 1 > 0 := Nat.succ_pos m
        cases hblk with
        | inl hsk =>
          -- Disagrees at most at row r₁.succ!
          let e₁ : Fin ((m + 1) * (m + 1)) :=
            match s r₁.succ with | none => gridIdx ⟨0, hn⟩ v₀ | some v => gridIdx r₁.succ v
          refine ⟨e₁, fun e he => ?_⟩
          let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
          let c : Fin (m + 1) := ⟨e.val % (m + 1), Nat.mod_lt e.val hn⟩
          have hde : e = gridIdx r c := gridIdx_decomp hn e
          rw [hde, specToSub_gridIdx] at he
          rw [hde]
          cases hr : r.val with
          | zero =>
            have hr0 : r = ⟨0, hn⟩ := Fin.ext hr
            rw [hr0, h0] at he; cases he
          | succ k =>
            have hk : k < m := by have := r.isLt; omega
            let rk : Fin m := ⟨k, hk⟩
            have hrs : r = rk.succ := Fin.ext (by simp [Fin.succ, rk, hr])
            rw [hrs] at he ⊢
            by_cases hrk : rk = r₁
            · subst hrk
              cases hsr : s rk.succ with
              | none => simp [hsr] at he
              | some v =>
                simp only [hsr] at he
                have hvc : v = c := (beq_fin_eq ..).mp he
                have heq : gridIdx rk.succ c = e₁ := by simp [e₁, hsr, hvc]
                rw [heq]; exact sInsert_self _ _
            · have hmt := (List.all_eq_true.mp hsk) rk (List.mem_finRange rk)
              simp only [beq_fin_false_of_ne hrk, Bool.false_eq_true, ite_false] at hmt
              cases hsr : s rk.succ with
              | none => simp [hsr] at he
              | some v =>
                simp only [hsr] at he hmt
                have hvc : v = c := (beq_fin_eq ..).mp he
                by_cases hge : gridIdx rk.succ c = e₁
                · rw [hge]; exact sInsert_self _ _
                · rw [sInsert_ne _ hge, tupleSub_gridIdx_succ, ← hvc]; exact hmt
        | inr hfl =>
          -- Disagrees at most at row r₂.succ!
          let e₂ : Fin ((m + 1) * (m + 1)) :=
            match s r₂.succ with | none => gridIdx ⟨0, hn⟩ v₀ | some v => gridIdx r₂.succ v
          refine ⟨e₂, fun e he => ?_⟩
          let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
          let c : Fin (m + 1) := ⟨e.val % (m + 1), Nat.mod_lt e.val hn⟩
          have hde : e = gridIdx r c := gridIdx_decomp hn e
          rw [hde, specToSub_gridIdx] at he
          rw [hde]
          cases hr : r.val with
          | zero =>
            have hr0 : r = ⟨0, hn⟩ := Fin.ext hr
            rw [hr0, h0] at he; cases he
          | succ k =>
            have hk : k < m := by have := r.isLt; omega
            let rk : Fin m := ⟨k, hk⟩
            have hrs : r = rk.succ := Fin.ext (by simp [Fin.succ, rk, hr])
            rw [hrs] at he ⊢
            by_cases hrk : rk = r₂
            · subst hrk
              cases hsr : s rk.succ with
              | none => simp [hsr] at he
              | some v =>
                simp only [hsr] at he
                have hvc : v = c := (beq_fin_eq ..).mp he
                have heq : gridIdx rk.succ c = e₂ := by simp [e₂, hsr, hvc]
                rw [heq]; exact sInsert_self _ _
            · have hmt := (List.all_eq_true.mp hfl) rk (List.mem_finRange rk)
              cases hsr : s rk.succ with
              | none => simp [hsr] at he
              | some v =>
                simp only [hsr, beq_fin_false_of_ne hrk, Bool.false_eq_true, ite_false] at he hmt
                have hvc : v = c := (beq_fin_eq ..).mp he
                by_cases hge : gridIdx rk.succ c = e₂
                · rw [hge]; exact sInsert_self _ _
                · rw [sInsert_ne _ hge, tupleSub_gridIdx_succ, ← hvc]; exact hmt

-- Helper: `card (sInsert S x) ≤ card S + 1` ALWAYS!
theorem subCard_insert_le {N : Nat} (S : Subset N) (x : Fin N) :
    subCard (sInsert S x) ≤ subCard S + 1 := by
  cases hx : S x
  · rw [subCard_insert_of_false S x hx]; exact Nat.le_refl _
  · have heq : sInsert S x = S := by
      funext i
      by_cases hix : i = x
      · subst hix; rw [sInsert_self, hx]
      · rw [sInsert_ne S hix]
    rw [heq]; omega

-- DISJOINTNESS OF `blockPred` FOR DISTINCT CIRCUITS OF A COPAVING MATROID!!
theorem blockPred_disjoint {m : Nat} (hm : m + 1 ≥ 3)
    (M : Matroid ((m + 1) * (m + 1)) (m + 1)) (hcop : M.isCopaving)
    {s₁ s₂ : RowSpec (m + 1)} (h1 : M.isCircuit (specToSub s₁)) (h2 : M.isCircuit (specToSub s₂))
    (hne : s₁ ≠ s₂) (t : Fin m → Fin (m + 1))
    (hb1 : blockPred (by omega) s₁ t = true) (hb2 : blockPred (by omega) s₂ t = true) : False := by
  have hrlt : m + 1 < (m + 1) * (m + 1) := by
    have : 2 * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega)
    omega
  have hne_sub : specToSub s₁ ≠ specToSub s₂ := fun h => hne (specToSub_inj h)
  have hsep : (m + 1) + 2 ≤ subCard (sUnion (specToSub s₁) (specToSub s₂)) :=
    M.copaving_circuit_union_ge hrlt hcop h1 h2 hne_sub
  have hg1 := spec_minus_tupleSub_of_blockPred (by omega) s₁ t hb1
  have hg2 := spec_minus_tupleSub_of_blockPred (by omega) s₂ t hb2
  -- Show `sUnion (specToSub s₁) (specToSub s₂)` is contained in a set of size ≤ m + 2, contradiction!
  cases h01 : s₁ ⟨0, Nat.succ_pos m⟩ with
  | some v₁ =>
    cases h02 : s₂ ⟨0, Nat.succ_pos m⟩ with
    | some v₂ =>
      -- Both touch row 0! Union ⊆ tupleSub v₁ t ∪ {gridIdx 0 v₂}, size ≤ (m + 1) + 1 = m + 2!
      let e₂ := gridIdx ⟨0, Nat.succ_pos m⟩ v₂
      have hsub : isSub (sUnion (specToSub s₁) (specToSub s₂)) (sInsert (tupleSub v₁ t) e₂) := by
        intro e he
        cases Bool.or_eq_true .. |>.mp he with
        | inl he1 =>
          by_cases hee : e = e₂
          · subst hee; exact sInsert_self _ _
          · rw [sInsert_ne _ hee]; exact hg1.1 v₁ h01 e he1
        | inr he2 =>
          have h2t := hg2.1 v₂ h02 e he2
          have hn : m + 1 > 0 := Nat.succ_pos m
          let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
          let c : Fin (m + 1) := ⟨e.val % (m + 1), Nat.mod_lt e.val hn⟩
          have hde : e = gridIdx r c := gridIdx_decomp hn e
          rw [hde] at h2t ⊢
          cases hr : r.val with
          | zero =>
            have hr0 : r = ⟨0, hn⟩ := Fin.ext hr
            rw [hr0, tupleSub_gridIdx_zero] at h2t
            have hvc : v₂ = c := (beq_fin_eq ..).mp h2t
            have : gridIdx r c = e₂ := by simp [e₂, hr0, hvc]
            rw [this]; exact sInsert_self _ _
          | succ k =>
            have hk : k < m := by have := r.isLt; omega
            have hrs : r = (⟨k, hk⟩ : Fin m).succ := Fin.ext (by simp [Fin.succ, hr])
            rw [hrs, tupleSub_gridIdx_succ] at h2t
            by_cases hee : gridIdx r c = e₂
            · rw [hee]; exact sInsert_self _ _
            · rw [sInsert_ne _ hee, hrs, tupleSub_gridIdx_succ]; exact h2t
      have hle := subCard_mono hsub
      have hins := subCard_insert_le (tupleSub v₁ t) e₂
      rw [subCard_tupleSub] at hins
      omega
    | none =>
      -- s₁ touches row 0 (v₁), s₂ misses row 0!
      -- Use v₁ for BOTH! s₁ ⊆ tupleSub v₁ t, and s₂ ⊆ tupleSub v₁ t ∪ {e₂}!
      obtain ⟨e₂, hsub2⟩ := hg2.2 h02 v₁
      have hsub : isSub (sUnion (specToSub s₁) (specToSub s₂)) (sInsert (tupleSub v₁ t) e₂) := by
        intro e he
        cases Bool.or_eq_true .. |>.mp he with
        | inl he1 =>
          by_cases hee : e = e₂
          · subst hee; exact sInsert_self _ _
          · rw [sInsert_ne _ hee]; exact hg1.1 v₁ h01 e he1
        | inr he2 => exact hsub2 e he2
      have hle := subCard_mono hsub
      have hins := subCard_insert_le (tupleSub v₁ t) e₂
      rw [subCard_tupleSub] at hins
      omega
  | none =>
    cases h02 : s₂ ⟨0, Nat.succ_pos m⟩ with
    | some v₂ =>
      obtain ⟨e₁, hsub1⟩ := hg1.2 h01 v₂
      have hsub : isSub (sUnion (specToSub s₁) (specToSub s₂)) (sInsert (tupleSub v₂ t) e₁) := by
        intro e he
        cases Bool.or_eq_true .. |>.mp he with
        | inl he1 => exact hsub1 e he1
        | inr he2 =>
          by_cases hee : e = e₁
          · subst hee; exact sInsert_self _ _
          · rw [sInsert_ne _ hee]; exact hg2.1 v₂ h02 e he2
      have hle := subCard_mono hsub
      have hins := subCard_insert_le (tupleSub v₂ t) e₁
      rw [subCard_tupleSub] at hins
      omega
    | none =>
      -- BOTH s₁ and s₂ miss row 0! So BOTH live inside rows 1..m (`subCard ≤ m` for the tail!)
      -- Specifically, `specToSub s₁ ∪ specToSub s₂ ⊆ tailSub t ∪ {e₁, e₂}` where `tailSub t` has size `m`!!
      -- Thus size ≤ m + 2 < m + 3 = (m + 1) + 2!
      let z0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      obtain ⟨e₁, hsub1⟩ := hg1.2 h01 z0
      obtain ⟨e₂, hsub2⟩ := hg2.2 h02 z0
      let tailOnly := sErase (tupleSub z0 t) (gridIdx z0 z0)
      have htail_card : subCard tailOnly + 1 = m + 1 := by
        have hmem : tupleSub z0 t (gridIdx z0 z0) = true := by
          dsimp only [z0]; rw [tupleSub_gridIdx_zero]; simp
        have := subCard_erase_of_true (tupleSub z0 t) (gridIdx z0 z0) hmem
        rw [subCard_tupleSub] at this; exact this
      have hsub : isSub (sUnion (specToSub s₁) (specToSub s₂)) (sInsert (sInsert tailOnly e₁) e₂) := by
        intro e he
        have hne0 : e ≠ gridIdx z0 z0 := by
          intro h; subst h
          cases Bool.or_eq_true .. |>.mp he with
          | inl h' => rw [specToSub_gridIdx] at h'; dsimp only [z0] at h'; rw [h01] at h'; cases h'
          | inr h' => rw [specToSub_gridIdx] at h'; dsimp only [z0] at h'; rw [h02] at h'; cases h'
        cases Bool.or_eq_true .. |>.mp he with
        | inl he1 =>
          have h1' := hsub1 e he1
          by_cases hee2 : e = e₂
          · subst hee2; exact sInsert_self _ _
          · rw [sInsert_ne _ hee2]
            by_cases hee1 : e = e₁
            · subst hee1; exact sInsert_self _ _
            · rw [sInsert_ne _ hee1]; rw [sInsert_ne _ hee1] at h1'
              dsimp only [tailOnly]; rw [sErase_ne _ hne0]; exact h1'
        | inr he2 =>
          have h2' := hsub2 e he2
          by_cases hee2 : e = e₂
          · subst hee2; exact sInsert_self _ _
          · rw [sInsert_ne _ hee2]
            by_cases hee1 : e = e₁
            · subst hee1; exact sInsert_self _ _
            · rw [sInsert_ne _ hee1]; rw [sInsert_ne _ hee2] at h2'
              dsimp only [tailOnly]; rw [sErase_ne _ hne0]; exact h2'
      have hle := subCard_mono hsub
      have h1 := subCard_insert_le (sInsert tailOnly e₁) e₂
      have h2 := subCard_insert_le tailOnly e₁
      omega

-- THE HAMMING-PACKING WEIGHT BOUND FOR ONE COPAVING MATROID `M` (n = m + 1 ≥ 3)!!
noncomputable def rainbowCircuits {n : Nat} (M : Matroid (n * n) n) : List (RowSpec n) :=
  letI := Classical.propDecidable
  (allSpecs n).filter (fun s => decide (M.isCircuit (specToSub s)))

theorem mem_rainbowCircuits {n : Nat} (M : Matroid (n * n) n) (s : RowSpec n) :
    s ∈ rainbowCircuits M ↔ M.isCircuit (specToSub s) := by
  classical
  simp only [rainbowCircuits, List.mem_filter, allSpecs_complete, true_and, decide_eq_true_eq]

theorem rainbowCircuits_nodup {n : Nat} (M : Matroid (n * n) n) :
    (rainbowCircuits M).Nodup :=
  (allSpecs_nodup n).filter _

theorem hamming_packing_bound {m : Nat} (hm : m + 1 ≥ 3)
    (M : Matroid ((m + 1) * (m + 1)) (m + 1)) (hcop : M.isCopaving) (hll : M.isLoopless) :
    ((rainbowCircuits M).map (fun s => (m + 1) ^ (m + 1 - specCard s))).sum ≤ (m + 1) ^ m ∧
    (((rainbowCircuits M).map (fun s => (m + 1) ^ (m + 1 - specCard s))).sum = (m + 1) ^ m →
      (∀ s ∈ rainbowCircuits M, (s ⟨0, Nat.succ_pos m⟩).isSome = true) ∧
      (∀ t : Fin m → Fin (m + 1), ∃ s ∈ rainbowCircuits M, blockPred (by omega) s t = true)) := by
  let cs := rainbowCircuits M
  let blk : RowSpec (m + 1) → List (Fin m → Fin (m + 1)) :=
    fun s => (allFuncs m (m + 1)).filter (blockPred (by omega) s)
  have hnd_cs : cs.Nodup := rainbowCircuits_nodup M
  have hnd_all : (allFuncs m (m + 1)).Nodup :=
    allMaps_nodup (List.finRange (m + 1)) (List.nodup_finRange _) m
  -- Disjointness of `blk s₁` and `blk s₂`
  have hflat_nd : (cs.flatMap blk).Nodup := by
    apply nodup_flatMap_disjoint hnd_cs
    · intro s _; exact hnd_all.filter _
    · intro s₁ hs1 s₂ hs2 hne t ht1 ht2
      exact blockPred_disjoint hm M hcop
        ((mem_rainbowCircuits M s₁).mp hs1) ((mem_rainbowCircuits M s₂).mp hs2) hne t
        (List.mem_filter.mp ht1).2 (List.mem_filter.mp ht2).2
  -- Total packed size ≤ |allFuncs m (m + 1)| = (m + 1)^m!
  have hpack_le : (cs.map (fun s => (blk s).length)).sum ≤ (m + 1) ^ m := by
    classical
    have hsub : ∀ t ∈ cs.flatMap blk, t ∈ allFuncs m (m + 1) := fun t _ =>
      allMaps_complete (List.finRange (m + 1)) List.mem_finRange m t
    have hle := nodup_length_le_of_subset (cs.flatMap blk) (allFuncs m (m + 1)) hflat_nd hsub
    rw [list_length_flatMap] at hle
    have hall_len : (allFuncs m (m + 1)).length = (m + 1) ^ m := by
      simp [allFuncs, allMaps_length]
    omega
  -- Pointwise comparison: `(m + 1) ^ (m + 1 - specCard s) ≤ (blk s).length` (strict if `s 0 = none`!)
  have hpt : ∀ s ∈ cs, (m + 1) ^ (m + 1 - specCard s) ≤ (blk s).length := by
    intro s hs
    have hcirc := (mem_rainbowCircuits M s).mp hs
    have hge2 : 2 ≤ specCard s := by
      rw [← subCard_specToSub]; exact M.circuit_card_ge_two hll hcirc
    cases h0 : s ⟨0, Nat.succ_pos m⟩ with
    | some v₀ => rw [blockPred_card_some (by omega) s h0]; exact Nat.le_refl _
    | none => exact Nat.le_of_lt (blockPred_card_none_gt (by omega) s h0 hge2)
  have hsum_le : (cs.map (fun s => (m + 1) ^ (m + 1 - specCard s))).sum ≤
      (cs.map (fun s => (blk s).length)).sum := list_sum_map_le cs _ _ hpt
  refine ⟨Nat.le_trans hsum_le hpack_le, ?_⟩
  intro heq
  constructor
  · intro s hs
    cases h0 : s ⟨0, Nat.succ_pos m⟩ with
    | some _ => rfl
    | none =>
      exfalso
      have hge2 : 2 ≤ specCard s := by
        rw [← subCard_specToSub]; exact M.circuit_card_ge_two hll ((mem_rainbowCircuits M s).mp hs)
      have hstrict := list_sum_map_lt cs (fun s => (m + 1) ^ (m + 1 - specCard s))
        (fun s => (blk s).length) hpt s hs (blockPred_card_none_gt (by omega) s h0 hge2)
      change (cs.map (fun s => (m + 1) ^ (m + 1 - specCard s))).sum = (m + 1) ^ m at heq
      omega
  · intro t
    have hlen_eq : (cs.flatMap blk).length = (allFuncs m (m + 1)).length := by
      rw [list_length_flatMap]
      have hall_len : (allFuncs m (m + 1)).length = (m + 1) ^ m := by simp [allFuncs, allMaps_length]
      change (cs.map (fun s => (m + 1) ^ (m + 1 - specCard s))).sum = (m + 1) ^ m at heq
      omega
    have ht_mem : t ∈ cs.flatMap blk :=
      Classical.byContradiction fun hnt => by
        classical
        let big := t :: cs.flatMap blk
        have hnd_big : big.Nodup := List.nodup_cons.mpr ⟨hnt, hflat_nd⟩
        have hsub : ∀ x ∈ big, x ∈ allFuncs m (m + 1) := fun x _ =>
          allMaps_complete (List.finRange (m + 1)) List.mem_finRange m x
        have hle := nodup_length_le_of_subset big (allFuncs m (m + 1)) hnd_big hsub
        have hbig_len : big.length = (cs.flatMap blk).length + 1 := List.length_cons
        omega
    obtain ⟨s, hs, htb⟩ := List.mem_flatMap.mp ht_mem
    exact ⟨s, hs, (List.mem_filter.mp htb).2⟩

-- ============================================================================
-- SECTION 8: DOUBLE COUNTING & MAIN THEOREMS 1b, 1a, 1c
-- ============================================================================

noncomputable def badColCount {n : Nat} (Ms : Fin n → Matroid (n * n) n)
    (p : Fin n → Fin n → Fin n) : Nat :=
  letI := Classical.propDecidable
  ((List.finRange n).filter (fun j => !decide ((Ms j).isBasis (colSubset p j)))).length

theorem col_bad_eq_circuit_count {n : Nat} (hn : n ≥ 3)
    (M : Matroid (n * n) n) (hcop : M.isCopaving)
    (p : Fin n → Fin n → Fin n) (j : Fin n) :
    (letI := Classical.propDecidable; if M.isBasis (colSubset p j) then 0 else 1) =
    ((rainbowCircuits M).filter (fun s =>
      (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v))).length := by
  classical
  have hrlt : n < n * n := by
    have : 2 * n ≤ n * n := Nat.mul_le_mul_right n (by omega); omega
  let fl := (rainbowCircuits M).filter (fun s =>
    (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v))
  change (if M.isBasis (colSubset p j) then 0 else 1) = fl.length
  by_cases hB : M.isBasis (colSubset p j)
  · simp only [hB, ite_true]
    cases hf : fl with
    | nil => rfl
    | cons s _ =>
      exfalso
      have hs : s ∈ fl := by rw [hf]; exact List.mem_cons_self ..
      have ⟨hmem, hmt⟩ := List.mem_filter.mp hs
      have hcirc := (mem_rainbowCircuits M s).mp hmem
      have hsub := (isSub_spec_col_iff s p j).mpr hmt
      exact hcirc.1 ⟨colSubset p j, hB, hsub⟩
  · simp only [hB, ite_false]
    have hnot_all : ¬ ∀ C, M.isCircuit C → ¬ isSub C (colSubset p j) := fun hall =>
      hB ((M.basis_iff_no_circuit (subCard_colSubset p j)).mpr hall)
    have hex : ∃ C, M.isCircuit C ∧ isSub C (colSubset p j) :=
      Classical.byContradiction fun hnone => hnot_all fun C hC hsub => hnone ⟨C, hC, hsub⟩
    obtain ⟨C, hC, hCsub⟩ := hex
    obtain ⟨s₀, hs₀⟩ := exists_spec_of_sub_col hCsub
    have hs₀_mem : s₀ ∈ fl := List.mem_filter.mpr
      ⟨(mem_rainbowCircuits M s₀).mpr (hs₀.symm ▸ hC), (isSub_spec_col_iff s₀ p j).mp (hs₀.symm ▸ hCsub)⟩
    have huniq : ∀ s ∈ fl, s = s₀ := fun s hs =>
      Classical.byContradiction fun hne => by
        have ⟨hmem, hmt⟩ := List.mem_filter.mp hs
        have hcirc := (mem_rainbowCircuits M s).mp hmem
        have hsub1 := (isSub_spec_col_iff s p j).mpr hmt
        have hsub2 : isSub (specToSub s₀) (colSubset p j) := hs₀.symm ▸ hCsub
        have hsep := M.copaving_circuit_union_ge hrlt hcop hcirc (hs₀.symm ▸ hC) (fun h => hne (specToSub_inj h))
        have hu : isSub (sUnion (specToSub s) (specToSub s₀)) (colSubset p j) := fun e he => by
          cases Bool.or_eq_true .. |>.mp he with
          | inl h1 => exact hsub1 e h1
          | inr h2 => exact hsub2 e h2
        have hle := subCard_mono hu
        rw [subCard_colSubset] at hle
        omega
    have hnd : fl.Nodup := (rainbowCircuits_nodup M).filter _
    cases hf : fl with
    | nil => rw [hf] at hs₀_mem; cases hs₀_mem
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b _ =>
        exfalso
        have ha : a = s₀ := huniq a (by rw [hf]; exact List.mem_cons_self ..)
        have hb : b = s₀ := huniq b (by rw [hf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
        rw [hf, List.nodup_cons] at hnd
        exact hnd.1 (ha ▸ hb ▸ List.mem_cons_self ..)

-- Exact double-counting identity!
theorem sum_badColCount_eq {n : Nat} (hn : n ≥ 3)
    (Ms : Fin n → Matroid (n * n) n) (hcop : ∀ j, (Ms j).isCopaving) :
    ((allArrs n).map (badColCount Ms)).sum =
      ((List.finRange n).map (fun j =>
        ((rainbowCircuits (Ms j)).map (fun s => n ^ (n - specCard s))).sum)).sum *
      (permSlotCount n (by omega)) ^ n := by
  classical
  have hpos : n > 0 := by omega
  -- Rewrite badColCount Ms p as sum over j of indicator(j bad)
  have hbad : ∀ p, badColCount Ms p =
      ((List.finRange n).map (fun j => if (Ms j).isBasis (colSubset p j) then 0 else 1)).sum := by
    intro p
    have haux : ∀ l : List (Fin n),
        (l.filter (fun j => !decide ((Ms j).isBasis (colSubset p j)))).length =
        (l.map (fun j => if (Ms j).isBasis (colSubset p j) then 0 else 1)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons j t ih =>
        by_cases hB : (Ms j).isBasis (colSubset p j)
        · simp [List.filter, hB, ih]
        · simp [List.filter, hB, ih]; omega
    exact haux (List.finRange n)
  have h1 : ((allArrs n).map (badColCount Ms)).sum =
      ((allArrs n).map (fun p =>
        ((List.finRange n).map (fun j => if (Ms j).isBasis (colSubset p j) then 0 else 1)).sum)).sum := by
    congr 1; apply List.map_congr_left; intro p _; exact hbad p
  rw [h1, list_sum_swap]
  -- For each j, replace indicator by sum over s ∈ rainbowCircuits (Ms j) and swap sums!
  have hcol_j : ∀ j : Fin n,
      ((allArrs n).map (fun p => if (Ms j).isBasis (colSubset p j) then 0 else 1)).sum =
      ((rainbowCircuits (Ms j)).map (fun s => n ^ (n - specCard s))).sum *
        (permSlotCount n hpos) ^ n := by
    intro j
    have hstep1 : ∀ p, (if (Ms j).isBasis (colSubset p j) then 0 else 1) =
        ((rainbowCircuits (Ms j)).map (fun s =>
          if (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v)
          then 1 else 0)).sum := by
      intro p
      rw [col_bad_eq_circuit_count hn (Ms j) (hcop j) p j]
      have haux : ∀ (l : List (RowSpec n)) (q : RowSpec n → Bool),
          (l.filter q).length = (l.map (fun s => if q s then 1 else 0)).sum := by
        intro l q
        induction l with
        | nil => simp
        | cons x t ih => cases hqx : q x <;> simp [List.filter, hqx, ih] <;> omega
      exact haux _ _
    have h2 : ((allArrs n).map (fun p => if (Ms j).isBasis (colSubset p j) then 0 else 1)).sum =
        ((allArrs n).map (fun p =>
          ((rainbowCircuits (Ms j)).map (fun s =>
            if (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v)
            then 1 else 0)).sum)).sum := by
      congr 1; apply List.map_congr_left; intro p _; exact hstep1 p
    rw [h2, list_sum_swap, ← list_sum_map_mul_right]
    congr 1
    apply List.map_congr_left
    intro s _
    have hfilt : ((allArrs n).map (fun p =>
        if (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v)
        then 1 else 0)).sum =
        ((allArrs n).filter (fun p =>
          (List.finRange n).all (fun r => match s r with | none => true | some v => p r j == v))).length := by
      have haux : ∀ (l : List (Fin n → Fin n → Fin n)) (q : (Fin n → Fin n → Fin n) → Bool),
          (l.map (fun p => if q p then 1 else 0)).sum = (l.filter q).length := by
        intro l q
        induction l with
        | nil => simp
        | cons x t ih => cases hqx : q x <;> simp [List.filter, hqx, ih] <;> omega
      exact haux _ _
    rw [hfilt, count_arrs_matching_spec hpos s j]
  have hfin : (List.finRange n).map (fun j =>
        ((allArrs n).map (fun p => if (Ms j).isBasis (colSubset p j) then 0 else 1)).sum) =
      (List.finRange n).map (fun j =>
        ((rainbowCircuits (Ms j)).map (fun s => n ^ (n - specCard s))).sum *
          (permSlotCount n hpos) ^ n) :=
    List.map_congr_left (fun j _ => hcol_j j)
  rw [hfin, list_sum_map_mul_right]

-- Construct a single row permutation mapping col 0 to v₀ and col 1 to v₁ (when v₀ ≠ v₁)!
def permTwo {n : Nat} (hn : n ≥ 2) (v₀ v₁ : Fin n) : Fin n → Fin n :=
  let c0 : Fin n := ⟨0, by omega⟩
  let c1 : Fin n := ⟨1, by omega⟩
  -- Apply swapVal c0 v₀ first, then map image of c1 to v₁!
  let f₁ := swapVal c0 v₀
  fun j => swapVal (f₁ c1) v₁ (f₁ j)

theorem permTwo_spec {n : Nat} (hn : n ≥ 2) {v₀ v₁ : Fin n} (hne : v₀ ≠ v₁) :
    isInjB n (permTwo hn v₀ v₁) = true ∧
    permTwo hn v₀ v₁ ⟨0, by omega⟩ = v₀ ∧
    permTwo hn v₀ v₁ ⟨1, by omega⟩ = v₁ := by
  let c0 : Fin n := ⟨0, by omega⟩
  let c1 : Fin n := ⟨1, by omega⟩
  let f₁ := swapVal c0 v₀
  have hc01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
  have hf1_0 : f₁ c0 = v₀ := by simp [f₁, swapVal]
  have hf1_1_ne : f₁ c1 ≠ v₀ := fun h => hc01.symm (swapVal_inj c0 v₀ (h.trans hf1_0.symm))
  refine ⟨isInjB_comp_swapVal (f₁ c1) v₁ (isInjB_swapVal c0 v₀), ?_, ?_⟩
  · show swapVal (f₁ c1) v₁ (f₁ c0) = v₀
    rw [hf1_0]
    simp [swapVal, beq_fin_false_of_ne hf1_1_ne.symm, beq_fin_false_of_ne hne]
  · show swapVal (f₁ c1) v₁ (f₁ c1) = v₁
    simp [swapVal]

-- Helper: given an option v_a and option v_b in Fin n (n ≥ 3) that don't both equal the same element,
-- pick distinct (a, b) respecting both!
theorem pick_distinct_pair {n : Nat} (hn : n ≥ 3) (o₁ o₂ : Option (Fin n))
    (hdisj : ∀ x, o₁ = some x → o₂ ≠ some x) :
    ∃ a b : Fin n, a ≠ b ∧ (∀ x, o₁ = some x → a = x) ∧ (∀ y, o₂ = some y → b = y) := by
  cases o₁ with
  | none =>
    cases o₂ with
    | none =>
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
      intro h; have := congrArg Fin.val h; simp at this
    | some y =>
      exact ⟨nextFin (by omega) y, y, nextFin_ne (by omega) y, (fun _ h => nomatch h), (fun _ h => Option.some.inj h)⟩
  | some x =>
    cases o₂ with
    | none =>
      exact ⟨x, nextFin (by omega) x, (nextFin_ne (by omega) x).symm, (fun _ h => Option.some.inj h), (fun _ h => nomatch h)⟩
    | some y =>
      have hxy : x ≠ y := fun h => hdisj x rfl (h ▸ rfl)
      exact ⟨x, y, hxy, fun _ h => Option.some.inj h, fun _ h => Option.some.inj h⟩

-- Helper: pick an element of `Fin n` (n ≥ 3) different from two given elements `a, b : Fin n`!
theorem exists_ne_two {n : Nat} (hn : n ≥ 3) (a b : Fin n) :
    ∃ x : Fin n, x ≠ a ∧ x ≠ b := by
  let x0 : Fin n := ⟨0, by omega⟩
  let x1 : Fin n := ⟨1, by omega⟩
  let x2 : Fin n := ⟨2, by omega⟩
  by_cases h0 : x0 ≠ a ∧ x0 ≠ b
  · exact ⟨x0, h0⟩
  · by_cases h1 : x1 ≠ a ∧ x1 ≠ b
    · exact ⟨x1, h1⟩
    · refine ⟨x2, ?_, ?_⟩
      · intro h2a; subst h2a
        have ha0 : x0 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x0, x2] at this
        have ha1 : x1 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x1, x2] at this
        have hb0 : x0 = b := Classical.byContradiction fun hne => h0 ⟨ha0, hne⟩
        have hb1 : x1 = b := Classical.byContradiction fun hne => h1 ⟨ha1, hne⟩
        have h01 : x0 = x1 := hb0.trans hb1.symm
        have := congrArg Fin.val h01; simp [x0, x1] at this
      · intro h2b; subst h2b
        have hb0 : x0 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x0, x2] at this
        have hb1 : x1 ≠ x2 := fun h => by have := congrArg Fin.val h; simp [x1, x2] at this
        have ha0 : x0 = a := Classical.byContradiction fun hne => h0 ⟨hne, hb0⟩
        have ha1 : x1 = a := Classical.byContradiction fun hne => h1 ⟨hne, hb1⟩
        have h01 : x0 = x1 := ha0.trans ha1.symm
        have := congrArg Fin.val h01; simp [x0, x1] at this

-- ============================================================================
-- THEOREM 1b: MULTI-MATROID COPAVING ROTA'S BASIS CONJECTURE (ALL n ≥ 3)
-- (Exact Dual of Geelen–Humphries 2006!)
-- ============================================================================

theorem rota_multi_copaving {n : Nat} (hn : n ≥ 3)
    (Ms : Fin n → Matroid (n * n) n)
    (hcop : ∀ j, (Ms j).isCopaving)
    (hll : ∀ j, (Ms j).isLoopless) :
    ∃ p : Fin n → Fin n → Fin n,
      (∀ r : Fin n, IsBijective (p r)) ∧
      (∀ j : Fin n, (Ms j).isBasis (colSubset p j)) := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : m + 1 ≥ 3 := hn
    have hpos : m + 1 > 0 := Nat.succ_pos m
    let W : Fin (m + 1) → Nat := fun j =>
      ((rainbowCircuits (Ms j)).map (fun s => (m + 1) ^ (m + 1 - specCard s))).sum
    have hW_le : ∀ j, W j ≤ (m + 1) ^ m := fun j =>
      (hamming_packing_bound hm (Ms j) (hcop j) (hll j)).1
    have hsumW_le : ((List.finRange (m + 1)).map W).sum ≤ (m + 1) ^ (m + 1) := by
      have h1 := list_sum_map_le (List.finRange (m + 1)) W (fun _ => (m + 1) ^ m) (fun j _ => hW_le j)
      rw [list_sum_map_const, List.length_finRange] at h1
      rw [Nat.pow_succ, Nat.mul_comm]; exact h1
    let Q := permSlotCount (m + 1) hpos
    have hQpos : 0 < Q ^ (m + 1) := Nat.pow_pos (permSlotCount_pos hpos)
    have hdbl := sum_badColCount_eq hm Ms hcop
    have harr_len := allArrs_length hpos
    have finish : ∀ p ∈ allArrs (m + 1), badColCount Ms p = 0 →
        ∃ p' : Fin (m + 1) → Fin (m + 1) → Fin (m + 1),
          (∀ r, IsBijective (p' r)) ∧ (∀ j, (Ms j).isBasis (colSubset p' j)) := by
      intro p hp hzero
      refine ⟨p, ?_, ?_⟩
      · intro r
        have hpr : p r ∈ allPerms (m + 1) := by
          have hmem_map : ∀ (k : Nat) (f : Fin k → (Fin (m + 1) → Fin (m + 1))),
              f ∈ allMaps (allPerms (m + 1)) k → ∀ i, f i ∈ allPerms (m + 1) := by
            intro k
            induction k with
            | zero => intro _ _ i; exact Fin.elim0 i
            | succ k ihk =>
              intro f hf i
              obtain ⟨a, ha, hrest⟩ := List.mem_flatMap.mp hf
              obtain ⟨g, hg, heq⟩ := List.mem_map.mp hrest
              subst heq
              cases iv : i.val with
              | zero =>
                have hi0 : i = ⟨0, Nat.succ_pos k⟩ := Fin.ext iv
                rw [hi0, consFin_zero_mk]; exact ha
              | succ t =>
                have ht : t < k := by have := i.isLt; omega
                have his : i = (⟨t, ht⟩ : Fin k).succ := Fin.ext (by simp [Fin.succ, iv])
                rw [his, consFin_succ]; exact ihk g hg ⟨t, ht⟩
          exact hmem_map (m + 1) p hp r
        have hinj : ∀ a b : Fin (m + 1), p r a = p r b → a = b :=
          (isInjB_iff (p r)).mp ((mem_allPerms_iff (p r)).mp hpr)
        refine ⟨hinj, ?_⟩
        intro y
        let img := (List.finRange (m + 1)).map (p r)
        have hnd : img.Nodup := nodup_map_of_inj (List.nodup_finRange _) (fun a _ b _ h => hinj a b h)
        have hy_mem : y ∈ img :=
          Classical.byContradiction fun hny => by
            have hle := nodup_length_le_of_subset (y :: img) (List.finRange (m + 1))
              (List.nodup_cons.mpr ⟨hny, hnd⟩) (fun _ _ => List.mem_finRange _)
            have h1 : (y :: img).length = m + 2 := by simp [img]
            have h2 : (List.finRange (m + 1)).length = m + 1 := List.length_finRange
            omega
        obtain ⟨x, _, hxy⟩ := List.mem_map.mp hy_mem
        exact ⟨x, hxy⟩
      · intro j
        classical
        exact Classical.byContradiction fun hnb => by
          have hjmem : j ∈ (List.finRange (m + 1)).filter (fun j => !decide ((Ms j).isBasis (colSubset p j))) :=
            List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hnb]⟩
          have hpos' : 0 < badColCount Ms p := List.length_pos_of_mem hjmem
          omega
    -- Case split: strictly `< (m+1)^(m+1)` vs equality `= (m+1)^(m+1)`!
    by_cases hlt : ((List.finRange (m + 1)).map W).sum < (m + 1) ^ (m + 1)
    · have hsum_lt : ((allArrs (m + 1)).map (badColCount Ms)).sum < (allArrs (m + 1)).length := by
        rw [hdbl, harr_len]
        exact Nat.mul_lt_mul_of_pos_right hlt hQpos
      obtain ⟨p, hp, hz⟩ := exists_zero_of_sum_lt (allArrs (m + 1)) (badColCount Ms) hsum_lt
      exact finish p hp hz
    · -- Equality case! Every `W j = (m + 1)^m`!
      have hsum_eq : ((List.finRange (m + 1)).map W).sum = (m + 1) ^ (m + 1) := by omega
      have hWj_eq : ∀ j : Fin (m + 1), W j = (m + 1) ^ m := fun j =>
        Classical.byContradiction fun hne => by
          have hltj : W j < (m + 1) ^ m := by have := hW_le j; omega
          have hstrict := list_sum_map_lt (List.finRange (m + 1)) W (fun _ => (m + 1) ^ m)
            (fun i _ => hW_le i) j (List.mem_finRange j) hltj
          rw [list_sum_map_const, List.length_finRange] at hstrict
          have hpow : (m + 1) * (m + 1) ^ m = (m + 1) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
          omega
      let c0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
      let c1 : Fin (m + 1) := ⟨1, by omega⟩
      have hsat0 := (hamming_packing_bound hm (Ms c0) (hcop c0) (hll c0)).2 (hWj_eq c0)
      have hsat1 := (hamming_packing_bound hm (Ms c1) (hcop c1) (hll c1)).2 (hWj_eq c1)
      -- 1) Pick ANY `s₁ ∈ rainbowCircuits (Ms c0)` (exists by `hsat0.2` applied to constant 0 tuple!)
      obtain ⟨s₁, hs1_mem, _⟩ := hsat0.2 (fun _ => c0)
      have hs1_row0_some := hsat0.1 s₁ hs1_mem
      cases hs1_0 : s₁ ⟨0, Nat.succ_pos m⟩ with
      | none => rw [hs1_0] at hs1_row0_some; cases hs1_row0_some
      | some v₁0 =>
        -- 2) Construct a tail tuple `t : Fin m → Fin (m + 1)` avoiding `s₁` in EVERY tail row!
        let t : Fin m → Fin (m + 1) := fun r =>
          match s₁ r.succ with
          | none => c0
          | some v => nextFin (by omega) v
        have ht_avoids : ∀ r : Fin m, ∀ v, s₁ r.succ = some v → t r ≠ v := by
          intro r v hv; simp [t, hv]; exact nextFin_ne (by omega) v
        -- By saturation of `Ms c1`, `t` is covered by some `s₂ ∈ rainbowCircuits (Ms c1)`!
        obtain ⟨s₂, hs2_mem, hs2_blk⟩ := hsat1.2 t
        have hs2_row0_some := hsat1.1 s₂ hs2_mem
        cases hs2_0 : s₂ ⟨0, Nat.succ_pos m⟩ with
        | none => rw [hs2_0] at hs2_row0_some; cases hs2_row0_some
        | some v₂0 =>
          -- Find a circuit `sStar ∈ rainbowCircuits (Ms c1)` DISJOINT from `s₁` in EVERY row `0..m`!
          have hex_disj : ∃ sStar ∈ rainbowCircuits (Ms c1),
              ∀ r : Fin (m + 1), ∀ x, s₁ r = some x → sStar r ≠ some x := by
            by_cases hv_ne : v₂0 ≠ v₁0
            · refine ⟨s₂, hs2_mem, fun r x hx => ?_⟩
              cases hr : r.val with
              | zero =>
                have hr0 : r = ⟨0, Nat.succ_pos m⟩ := Fin.ext hr
                rw [hr0, hs1_0] at hx; have hxv := Option.some.inj hx; subst hxv
                rw [hr0, hs2_0]; exact fun h => hv_ne (Option.some.inj h)
              | succ k =>
                have hk : k < m := by have := r.isLt; omega
                let rk : Fin m := ⟨k, hk⟩
                have hrs : r = rk.succ := Fin.ext (by simp [Fin.succ, rk, hr])
                rw [hrs] at hx ⊢
                intro hs2x
                simp only [blockPred, hs2_0] at hs2_blk
                have hmt := (List.all_eq_true.mp hs2_blk) rk (List.mem_finRange rk)
                rw [hs2x] at hmt
                exact ht_avoids rk x hx ((beq_fin_eq ..).mp hmt)
            · have hv_eq : v₂0 = v₁0 := Classical.byContradiction hv_ne
              have hge2 : 2 ≤ specCard s₂ := by
                rw [← subCard_specToSub]
                exact (Ms c1).circuit_card_ge_two (hll c1) ((mem_rainbowCircuits (Ms c1) s₂).mp hs2_mem)
              have htail_len := someTailRows_length_of_some s₂ hs2_0
              have htail_pos : 0 < (someTailRows s₂).length := by omega
              cases htr : someTailRows s₂ with
              | nil => rw [htr] at htail_pos; simp at htail_pos
              | cons rStar _ =>
                have hrStar_mem : rStar ∈ someTailRows s₂ := by rw [htr]; exact List.mem_cons_self ..
                have hrStar_some : (s₂ rStar.succ).isSome = true := (List.mem_filter.mp hrStar_mem).2
                cases hs2_r : s₂ rStar.succ with
                | none => simp [hs2_r] at hrStar_some
                | some vStar =>
                  let avoid1 : Fin (m + 1) := match s₁ rStar.succ with | none => vStar | some u => u
                  obtain ⟨w, hw1, hw2⟩ := exists_ne_two hm vStar avoid1
                  let t' : Fin m → Fin (m + 1) := fun r => if r == rStar then w else t r
                  have ht'_avoids : ∀ r : Fin m, ∀ v, s₁ r.succ = some v → t' r ≠ v := by
                    intro r v hv
                    dsimp only [t']
                    by_cases hrr : r = rStar
                    · subst hrr; simp only [beq_self_eq_true, ite_true]
                      have hav : avoid1 = v := by simp [avoid1, hv]
                      rwa [← hav]
                    · simp only [beq_fin_false_of_ne hrr, Bool.false_eq_true, ite_false]
                      exact ht_avoids r v hv
                  obtain ⟨s₂', hs2'_mem, hs2'_blk⟩ := hsat1.2 t'
                  have hs2'_row0 := hsat1.1 s₂' hs2'_mem
                  cases hs2'_0 : s₂' ⟨0, Nat.succ_pos m⟩ with
                  | none => rw [hs2'_0] at hs2'_row0; cases hs2'_row0
                  | some v₂'0 =>
                    have hs2'_ne : s₂' ≠ s₂ := by
                      intro heq; subst heq
                      simp only [blockPred, hs2_0] at hs2'_blk
                      have hmt := (List.all_eq_true.mp hs2'_blk) rStar (List.mem_finRange rStar)
                      simp only [hs2_r, t', beq_self_eq_true, ite_true] at hmt
                      exact hw1 ((beq_fin_eq ..).mp hmt)
                    have hv'_ne : v₂'0 ≠ v₁0 := by
                      intro hv'_eq
                      have hrlt : m + 1 < (m + 1) * (m + 1) := by
                        have : 2 * (m + 1) ≤ (m + 1) * (m + 1) := Nat.mul_le_mul_right (m + 1) (by omega); omega
                      have hsep := (Ms c1).copaving_circuit_union_ge hrlt (hcop c1)
                        ((mem_rainbowCircuits (Ms c1) s₂).mp hs2_mem)
                        ((mem_rainbowCircuits (Ms c1) s₂').mp hs2'_mem)
                        (fun h => hs2'_ne (specToSub_inj h).symm)
                      have hg2 := (spec_minus_tupleSub_of_blockPred (by omega) s₂ t hs2_blk).1 v₂0 hs2_0
                      have hg2' := (spec_minus_tupleSub_of_blockPred (by omega) s₂' t' hs2'_blk).1 v₂'0 hs2'_0
                      let eW := gridIdx rStar.succ w
                      have hsub : isSub (sUnion (specToSub s₂) (specToSub s₂')) (sInsert (tupleSub v₁0 t) eW) := by
                        intro e he
                        cases Bool.or_eq_true .. |>.mp he with
                        | inl he1 =>
                          by_cases hee : e = eW
                          · subst hee; exact sInsert_self _ _
                          · rw [sInsert_ne _ hee, ← hv_eq]; exact hg2 e he1
                        | inr he2 =>
                          have h2t := hg2' e he2
                          let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
                          let c : Fin (m + 1) := ⟨e.val % (m + 1), Nat.mod_lt e.val hpos⟩
                          have hde : e = gridIdx r c := gridIdx_decomp hpos e
                          rw [hde] at h2t ⊢
                          cases hr : r.val with
                          | zero =>
                            have hr0 : r = ⟨0, Nat.succ_pos m⟩ := Fin.ext hr
                            rw [hr0, tupleSub_gridIdx_zero, hv'_eq] at h2t
                            by_cases hee : gridIdx r c = eW
                            · rw [hee]; exact sInsert_self _ _
                            · rw [sInsert_ne _ hee, hr0, tupleSub_gridIdx_zero]; exact h2t
                          | succ k =>
                            have hk : k < m := by have := r.isLt; omega
                            let rk : Fin m := ⟨k, hk⟩
                            have hrs : r = rk.succ := Fin.ext (by simp [Fin.succ, rk, hr])
                            rw [hrs, tupleSub_gridIdx_succ] at h2t
                            by_cases hrr : rk = rStar
                            · subst hrr
                              simp only [t', beq_self_eq_true, ite_true] at h2t
                              have hwc : w = c := (beq_fin_eq ..).mp h2t
                              have : gridIdx r c = eW := by simp [eW, hrs, hwc]
                              rw [this]; exact sInsert_self _ _
                            · simp only [t', beq_fin_false_of_ne hrr, Bool.false_eq_true, ite_false] at h2t
                              by_cases hee : gridIdx r c = eW
                              · rw [hee]; exact sInsert_self _ _
                              · rw [sInsert_ne _ hee, hrs, tupleSub_gridIdx_succ]; exact h2t
                      have hle := subCard_mono hsub
                      have hins := subCard_insert_le (tupleSub v₁0 t) eW
                      rw [subCard_tupleSub] at hins
                      omega
                    refine ⟨s₂', hs2'_mem, fun r x hx => ?_⟩
                    cases hr : r.val with
                    | zero =>
                      have hr0 : r = ⟨0, Nat.succ_pos m⟩ := Fin.ext hr
                      rw [hr0, hs1_0] at hx; have hxv := Option.some.inj hx; subst hxv
                      rw [hr0, hs2'_0]; exact fun h => hv'_ne (Option.some.inj h)
                    | succ k =>
                      have hk : k < m := by have := r.isLt; omega
                      let rk : Fin m := ⟨k, hk⟩
                      have hrs : r = rk.succ := Fin.ext (by simp [Fin.succ, rk, hr])
                      rw [hrs] at hx ⊢
                      intro hs2'x
                      simp only [blockPred, hs2'_0] at hs2'_blk
                      have hmt := (List.all_eq_true.mp hs2'_blk) rk (List.mem_finRange rk)
                      rw [hs2'x] at hmt
                      exact ht'_avoids rk x hx ((beq_fin_eq ..).mp hmt)
          -- 3) Construct an explicit arrangement `p₀ ∈ allArrs (m + 1)` with `badColCount Ms p₀ ≥ 2`!
          obtain ⟨sStar, hsStar_mem, hsStar_disj⟩ := hex_disj
          have hrow_pair : ∀ r : Fin (m + 1), ∃ a b : Fin (m + 1),
              a ≠ b ∧ (∀ x, s₁ r = some x → a = x) ∧ (∀ y, sStar r = some y → b = y) :=
            fun r => pick_distinct_pair hm (s₁ r) (sStar r) (hsStar_disj r)
          let p₀ : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) := fun r =>
            let h := hrow_pair r
            let a := Classical.choose h
            let b := Classical.choose (Classical.choose_spec h)
            permTwo (by omega) a b
          have hp₀_mem : p₀ ∈ allArrs (m + 1) := by
            apply allMaps_mem_of_pointwise
            intro r
            have hspec := Classical.choose_spec (Classical.choose_spec (hrow_pair r))
            exact (mem_allPerms_iff _).mpr (permTwo_spec (by omega) hspec.1).1
          have hp₀_col0 : ¬ (Ms c0).isBasis (colSubset p₀ c0) := by
            intro hB
            have hcirc := (mem_rainbowCircuits (Ms c0) s₁).mp hs1_mem
            apply hcirc.1
            refine ⟨colSubset p₀ c0, hB, (isSub_spec_col_iff s₁ p₀ c0).mpr ?_⟩
            rw [List.all_eq_true]
            intro r _
            cases hsr : s₁ r with
            | none => rfl
            | some x =>
              have hspec := Classical.choose_spec (Classical.choose_spec (hrow_pair r))
              have hperm := permTwo_spec (by omega : m + 1 ≥ 2) hspec.1
              have hax : Classical.choose (hrow_pair r) = x := hspec.2.1 x hsr
              change (permTwo (by omega) (Classical.choose (hrow_pair r))
                (Classical.choose (Classical.choose_spec (hrow_pair r))) c0 == x) = true
              rw [hperm.2.1, hax]; simp
          have hp₀_col1 : ¬ (Ms c1).isBasis (colSubset p₀ c1) := by
            intro hB
            have hcirc := (mem_rainbowCircuits (Ms c1) sStar).mp hsStar_mem
            apply hcirc.1
            refine ⟨colSubset p₀ c1, hB, (isSub_spec_col_iff sStar p₀ c1).mpr ?_⟩
            rw [List.all_eq_true]
            intro r _
            cases hsr : sStar r with
            | none => rfl
            | some y =>
              have hspec := Classical.choose_spec (Classical.choose_spec (hrow_pair r))
              have hperm := permTwo_spec (by omega : m + 1 ≥ 2) hspec.1
              have hby : Classical.choose (Classical.choose_spec (hrow_pair r)) = y := hspec.2.2 y hsr
              change (permTwo (by omega) (Classical.choose (hrow_pair r))
                (Classical.choose (Classical.choose_spec (hrow_pair r))) c1 == y) = true
              rw [hperm.2.2, hby]; simp
          have hge2_bad : 2 ≤ badColCount Ms p₀ := by
            classical
            let lbad := (List.finRange (m + 1)).filter (fun j => !decide ((Ms j).isBasis (colSubset p₀ j)))
            have hc0_in : c0 ∈ lbad := List.mem_filter.mpr ⟨List.mem_finRange c0, by simp [hp₀_col0]⟩
            have hc1_in : c1 ∈ lbad := List.mem_filter.mpr ⟨List.mem_finRange c1, by simp [hp₀_col1]⟩
            have hc01 : c0 ≠ c1 := fun h => by have := congrArg Fin.val h; simp [c0, c1] at this
            have hle := nodup_length_le_of_subset [c0, c1] lbad
              (by simp [List.nodup_cons, hc01])
              (fun x hx => by
                cases List.mem_cons.mp hx with
                | inl h => exact h ▸ hc0_in
                | inr h => exact (List.mem_singleton.mp h) ▸ hc1_in)
            change 2 ≤ lbad.length
            exact hle
          have hsum_le' : ((allArrs (m + 1)).map (badColCount Ms)).sum ≤ (allArrs (m + 1)).length := by
            rw [hdbl, harr_len, hsum_eq]; exact Nat.le_refl _
          obtain ⟨p, hp, hz⟩ := exists_zero_of_sum_le_of_ge_two (allArrs (m + 1)) (badColCount Ms) hsum_le' p₀ hp₀_mem hge2_bad
          exact finish p hp hz

-- ============================================================================
-- THEOREM 1a: ROTA'S BASIS CONJECTURE FOR ALL COPAVING MATROIDS (ALL n ≥ 1)
-- ============================================================================

def rowSubset {n : Nat} (r : Fin n) : Subset (n * n) :=
  fun e =>
    if _ : n > 0 then
      (e.val / n) == r.val
    else false

theorem rowSubset_gridIdx {n : Nat} (r₀ r c : Fin n) :
    rowSubset r₀ (gridIdx r c) = (r == r₀) := by
  have hn : n > 0 := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hdiv : (r.val * n + c.val) / n = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt c.isLt, Nat.add_zero]
  simp only [rowSubset, gridIdx, hn, dite_true, hdiv]
  cases r; cases r₀; simp [BEq.beq]

theorem loopless_of_rows_bases {n : Nat} (M : Matroid (n * n) n)
    (hrows : ∀ r : Fin n, M.isBasis (rowSubset r)) : M.isLoopless := by
  intro e
  cases n with
  | zero => exact Fin.elim0 ⟨e.val, by have := e.isLt; simp at this⟩
  | succ m =>
    have hn : m + 1 > 0 := Nat.succ_pos m
    let r : Fin (m + 1) := ⟨e.val / (m + 1), Nat.div_lt_of_lt_mul e.isLt⟩
    refine ⟨rowSubset r, hrows r, ?_⟩
    rw [gridIdx_decomp hn e, rowSubset_gridIdx]; simp [r]

theorem fin2_cases (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) (x : Fin 2) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

theorem fin4_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (x : Fin 4) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

theorem rota_rank2_general (M : Matroid (2 * 2) 2)
    (hrows : ∀ r : Fin 2, M.isBasis (rowSubset r)) :
    ∃ p : Fin 2 → Fin 2 → Fin 2,
      (∀ r : Fin 2, IsBijective (p r)) ∧
      (∀ j : Fin 2, M.isBasis (colSubset p j)) := by
  let e00 := gridIdx (0 : Fin 2) (0 : Fin 2)
  let e01 := gridIdx (0 : Fin 2) (1 : Fin 2)
  let e10 := gridIdx (1 : Fin 2) (0 : Fin 2)
  let e11 := gridIdx (1 : Fin 2) (1 : Fin 2)
  have hid_bij : IsBijective (fun x : Fin 2 => x) := ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  let sw : Fin 2 → Fin 2 := fun x => if x == 0 then 1 else 0
  have hsw_bij : IsBijective sw := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · refine fin2_cases (fun a => ∀ b, sw a = sw b → a = b)
        (fin2_cases _ (fun _ => rfl) (fun h => by cases h))
        (fin2_cases _ (fun h => by cases h) (fun _ => rfl)) a b h
    · exact fin2_cases (fun y => ∃ x, sw x = y) ⟨1, rfl⟩ ⟨0, rfl⟩ y
  let p_id : Fin 2 → Fin 2 → Fin 2 := fun _ x => x
  let p_sw : Fin 2 → Fin 2 → Fin 2 := fun r x => if r == 0 then x else sw x
  by_cases hgood_id : M.isBasis (colSubset p_id 0) ∧ M.isBasis (colSubset p_id 1)
  · exact ⟨p_id, fun _ => hid_bij, fin2_cases _ hgood_id.1 hgood_id.2⟩
  · have hexch_pair : ∀ (a b c d : Fin (2 * 2)),
        M.isBasis (sInsert (sInsert (sEmpty 4) a) b) →
        M.isBasis (sInsert (sInsert (sEmpty 4) c) d) →
        a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        ¬ M.isBasis (sInsert (sInsert (sEmpty 4) a) c) →
        M.isBasis (sInsert (sInsert (sEmpty 4) a) d) ∧ M.isBasis (sInsert (sInsert (sEmpty 4) b) c) := by
      intro a b c d hab hcd hne_ab hne_cd hne_ac hne_ad hne_bc hne_bd hnot_ac
      have hpair_er : ∀ u v : Fin 4, u ≠ v →
          sErase (sInsert (sInsert (sEmpty 4) u) v) v = sInsert (sEmpty 4) u := by
        intro u v huv; funext i
        by_cases hiv : i = v
        · subst hiv; simp [sErase_self, sInsert_ne _ huv.symm, sEmpty]
        · rw [sErase_ne _ hiv, sInsert_ne _ hiv]
      have hpair_sym : ∀ u v : Fin 4,
          sInsert (sInsert (sEmpty 4) u) v = sInsert (sInsert (sEmpty 4) v) u := by
        intro u v; funext i
        by_cases hiu : i = u
        · subst hiu; by_cases huv : i = v
          · subst huv; simp [sInsert_self]
          · simp [sInsert_self, sInsert_ne _ huv]
        · by_cases hiv : i = v
          · subst hiv; simp [sInsert_self, sInsert_ne _ hiu]
          · simp [sInsert_ne _ hiu, sInsert_ne _ hiv]
      have had : M.isBasis (sInsert (sInsert (sEmpty 4) a) d) := by
        obtain ⟨z, hzcd, _, hBz⟩ := M.exchange _ _ hab hcd b
          (sInsert_self _ _) (by simp [sInsert_ne _ hne_bd, sInsert_ne _ hne_bc, sEmpty])
        rw [hpair_er a b hne_ab] at hBz
        by_cases hzd : z = d
        · exact hzd ▸ hBz
        · rw [sInsert_ne _ hzd] at hzcd
          by_cases hzc : z = c
          · exact absurd (hzc ▸ hBz) hnot_ac
          · rw [sInsert_ne _ hzc] at hzcd; cases hzcd
      have hbc : M.isBasis (sInsert (sInsert (sEmpty 4) b) c) := by
        obtain ⟨z, hzab, _, hBz⟩ := M.coexchange hab hcd
          (by rw [hpair_sym]; exact sInsert_self _ _)
          (by simp [sInsert_ne _ hne_ac.symm, sInsert_ne _ hne_bc.symm, sEmpty])
        by_cases hzb : z = b
        · subst hzb; rw [hpair_er a z hne_ab] at hBz; exact absurd hBz hnot_ac
        · rw [sInsert_ne _ hzb] at hzab
          by_cases hza : z = a
          · subst hza; rw [hpair_sym z b, hpair_er b z hne_ab.symm] at hBz; exact hBz
          · rw [sInsert_ne _ hza] at hzab; cases hzab
      exact ⟨had, hbc⟩
    have hrow0 : rowSubset (0 : Fin 2) = sInsert (sInsert (sEmpty 4) e00) e01 :=
      funext (fin4_cases _ rfl rfl rfl rfl)
    have hrow1 : rowSubset (1 : Fin 2) = sInsert (sInsert (sEmpty 4) e10) e11 :=
      funext (fin4_cases _ rfl rfl rfl rfl)
    have hcol_id0 : colSubset p_id 0 = sInsert (sInsert (sEmpty 4) e00) e10 :=
      funext (fin4_cases _ rfl rfl rfl rfl)
    have hcol_id1 : colSubset p_id 1 = sInsert (sInsert (sEmpty 4) e01) e11 :=
      funext (fin4_cases _ rfl rfl rfl rfl)
    have hcol_sw0 : colSubset p_sw 0 = sInsert (sInsert (sEmpty 4) e00) e11 :=
      funext (fin4_cases _ rfl rfl rfl rfl)
    have hcol_sw1 : colSubset p_sw 1 = sInsert (sInsert (sEmpty 4) e01) e10 :=
      funext (fin4_cases _ rfl rfl rfl rfl)
    have hB_r0 : M.isBasis (sInsert (sInsert (sEmpty 4) e00) e01) := hrow0 ▸ hrows 0
    have hB_r1 : M.isBasis (sInsert (sInsert (sEmpty 4) e10) e11) := hrow1 ▸ hrows 1
    have hpair_sym' : ∀ u v : Fin 4,
        sInsert (sInsert (sEmpty 4) u) v = sInsert (sInsert (sEmpty 4) v) u := by
      intro u v; funext i
      by_cases hiu : i = u
      · subst hiu; by_cases huv : i = v
        · subst huv; simp [sInsert_self]
        · simp [sInsert_self, sInsert_ne _ huv]
      · by_cases hiv : i = v
        · subst hiv; simp [sInsert_self, sInsert_ne _ hiu]
        · simp [sInsert_ne _ hiu, sInsert_ne _ hiv]
    have hsw_ok : M.isBasis (colSubset p_sw 0) ∧ M.isBasis (colSubset p_sw 1) := by
      by_cases hc0 : M.isBasis (colSubset p_id 0)
      · have hc1 : ¬ M.isBasis (colSubset p_id 1) := fun h => hgood_id ⟨hc0, h⟩
        rw [hcol_id1] at hc1
        have hres := hexch_pair e01 e00 e11 e10
          (hpair_sym' e00 e01 ▸ hB_r0) (hpair_sym' e10 e11 ▸ hB_r1)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc1
        rw [hcol_sw0, hcol_sw1]
        exact ⟨hres.2, hres.1⟩
      · rw [hcol_id0] at hc0
        have hres := hexch_pair e00 e01 e10 e11 hB_r0 hB_r1
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hc0
        rw [hcol_sw0, hcol_sw1]
        exact hres
    refine ⟨p_sw, fin2_cases _ (by simpa [p_sw] using hid_bij) (by simpa [p_sw] using hsw_bij),
            fin2_cases _ hsw_ok.1 hsw_ok.2⟩

theorem rota_copaving_all_n {n : Nat} (hn : n ≥ 1)
    (M : Matroid (n * n) n) (hcop : M.isCopaving)
    (hrows : ∀ r : Fin n, M.isBasis (rowSubset r)) :
    ∃ p : Fin n → Fin n → Fin n,
      (∀ r : Fin n, IsBijective (p r)) ∧
      (∀ j : Fin n, M.isBasis (colSubset p j)) := by
  by_cases h1 : n = 1
  · subst h1
    refine ⟨fun _ x => x, fun _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, fun j => ?_⟩
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    have heq : colSubset (fun (_ : Fin 1) (x : Fin 1) => x) 0 = rowSubset 0 := by
      funext e; have he : e = 0 := Fin.ext (by omega); subst he; rfl
    rw [heq]; exact hrows 0
  · by_cases h2 : n = 2
    · subst h2; exact rota_rank2_general M hrows
    · have hge3 : n ≥ 3 := by omega
      exact rota_multi_copaving hge3 (fun _ => M) (fun _ => hcop)
        (fun _ => loopless_of_rows_bases M hrows)

-- ============================================================================
-- THEOREM 1c: SHARPNESS AT n = 2 (EXPLICIT COUNTEREXAMPLE FOR TWO COPAVING MATROIDS)
-- ============================================================================

def mat2_0 : Matroid (2 * 2) 2 where
  isBasis B := subCard B = 2 ∧ ¬ (B 0 = true ∧ B 2 = true) ∧ ¬ (B 1 = true ∧ B 3 = true)
  card_eq _ h := h.1
  nonempty := ⟨rowSubset 0, by decide⟩
  exchange B₁ B₂ h1 h2 x hx1 hx2 := by
    have hcard_er : subCard (sErase B₁ x) = 1 := by have := subCard_erase_of_true B₁ x hx1; omega
    obtain ⟨u, hu_er⟩ := exists_true_of_card_pos (sErase B₁ x) (by omega)
    have hux : u ≠ x := fun h => by subst h; rw [sErase_self] at hu_er; cases hu_er
    have her_only : ∀ i, sErase B₁ x i = true → i = u := fun i hi =>
      Classical.byContradiction fun hne => by
        have h1' := subCard_erase_of_true (sErase B₁ x) u hu_er
        have h0 : subCard (sErase (sErase B₁ x) u) = 0 := by omega
        have hf := (subCard_eq_zero_iff _).mp h0 i
        rw [sErase_ne _ hne, hi] at hf; cases hf
    let partner0 : Fin 4 → Fin 4 := fun a => match a with
      | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 1
    let f : Fin 4 := partner0 u
    have hnot_both : ¬ (B₂ u = true ∧ B₂ f = true) :=
      fin4_cases (fun a => ¬ (B₂ a = true ∧ B₂ (partner0 a) = true))
        h2.2.1 h2.2.2 (fun ⟨a, b⟩ => h2.2.1 ⟨b, a⟩) (fun ⟨a, b⟩ => h2.2.2 ⟨b, a⟩) u
    have hex_y : ∃ y : Fin 4, B₂ y = true ∧ B₁ y = false ∧ y ≠ f := by
      have hB1_only : ∀ i, B₁ i = true → i = u ∨ i = x := fun i hi => by
        by_cases hix : i = x
        · exact Or.inr hix
        · exact Or.inl (her_only i (by rw [sErase_ne B₁ hix]; exact hi))
      cases hbu : B₂ u
      · have her2 : 0 < subCard (sErase B₂ f) := by
          cases hbf : B₂ f
          · have : sErase B₂ f = B₂ := by
              funext i; by_cases hif : i = f
              · subst hif; rw [sErase_self, hbf]
              · rw [sErase_ne _ hif]
            rw [this, h2.1]; omega
          · have := subCard_erase_of_true B₂ f hbf; omega
        obtain ⟨y, hy⟩ := exists_true_of_card_pos (sErase B₂ f) her2
        have hyf : y ≠ f := fun h => by subst h; rw [sErase_self] at hy; cases hy
        have hy2 : B₂ y = true := by rwa [sErase_ne B₂ hyf] at hy
        have hy1 : B₁ y = false := by
          cases h' : B₁ y
          · rfl
          · cases hB1_only y h' with
            | inl h => rw [h, hbu] at hy2; cases hy2
            | inr h => rw [h, hx2] at hy2; cases hy2
        exact ⟨y, hy2, hy1, hyf⟩
      · have her2 : subCard (sErase B₂ u) = 1 := by have := subCard_erase_of_true B₂ u hbu; omega
        obtain ⟨y, hy⟩ := exists_true_of_card_pos (sErase B₂ u) (by omega)
        have hyu : y ≠ u := fun h => by subst h; rw [sErase_self] at hy; cases hy
        have hy2 : B₂ y = true := by rwa [sErase_ne B₂ hyu] at hy
        have hyf : y ≠ f := fun h => hnot_both ⟨hbu, h ▸ hy2⟩
        have hy1 : B₁ y = false := by
          cases h' : B₁ y
          · rfl
          · cases hB1_only y h' with
            | inl h => exact absurd h hyu
            | inr h => rw [h, hx2] at hy2; cases hy2
        exact ⟨y, hy2, hy1, hyf⟩
    obtain ⟨y, hy2, hy1, hyf⟩ := hex_y
    refine ⟨y, hy2, hy1, ?_, ?_⟩
    · rw [subCard_insert_erase B₁ hx1 hy1, h1.1]
    · have hmem_ins : ∀ i, sInsert (sErase B₁ x) y i = true → i = y ∨ i = u := fun i hi => by
        by_cases hiy : i = y
        · exact Or.inl hiy
        · rw [sInsert_ne _ hiy] at hi; exact Or.inr (her_only i hi)
      constructor
      · rintro ⟨h0, h2'⟩
        cases hmem_ins 0 h0 with
        | inl hy0 =>
          cases hmem_ins 2 h2' with
          | inl hy2' => rw [← hy0] at hy2'; cases hy2'
          | inr hu2 => exact hyf (by dsimp only [f, partner0]; rw [← hy0, ← hu2])
        | inr hu0 =>
          cases hmem_ins 2 h2' with
          | inl hy2' => exact hyf (by dsimp only [f, partner0]; rw [← hy2', ← hu0])
          | inr hu2 => rw [← hu0] at hu2; cases hu2
      · rintro ⟨h1', h3⟩
        cases hmem_ins 1 h1' with
        | inl hy1' =>
          cases hmem_ins 3 h3 with
          | inl hy3 => rw [← hy1'] at hy3; cases hy3
          | inr hu3 => exact hyf (by dsimp only [f, partner0]; rw [← hy1', ← hu3])
        | inr hu1' =>
          cases hmem_ins 3 h3 with
          | inl hy3 => exact hyf (by dsimp only [f, partner0]; rw [← hy3, ← hu1'])
          | inr hu3 => rw [← hu1'] at hu3; cases hu3

def mat2_1 : Matroid (2 * 2) 2 where
  isBasis B := subCard B = 2 ∧ ¬ (B 0 = true ∧ B 3 = true) ∧ ¬ (B 1 = true ∧ B 2 = true)
  card_eq _ h := h.1
  nonempty := ⟨rowSubset 0, by decide⟩
  exchange B₁ B₂ h1 h2 x hx1 hx2 := by
    have hcard_er : subCard (sErase B₁ x) = 1 := by have := subCard_erase_of_true B₁ x hx1; omega
    obtain ⟨u, hu_er⟩ := exists_true_of_card_pos (sErase B₁ x) (by omega)
    have hux : u ≠ x := fun h => by subst h; rw [sErase_self] at hu_er; cases hu_er
    have her_only : ∀ i, sErase B₁ x i = true → i = u := fun i hi =>
      Classical.byContradiction fun hne => by
        have h1' := subCard_erase_of_true (sErase B₁ x) u hu_er
        have h0 : subCard (sErase (sErase B₁ x) u) = 0 := by omega
        have hf := (subCard_eq_zero_iff _).mp h0 i
        rw [sErase_ne _ hne, hi] at hf; cases hf
    let partner1 : Fin 4 → Fin 4 := fun a => match a with
      | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 0
    let f : Fin 4 := partner1 u
    have hnot_both : ¬ (B₂ u = true ∧ B₂ f = true) :=
      fin4_cases (fun a => ¬ (B₂ a = true ∧ B₂ (partner1 a) = true))
        h2.2.1 h2.2.2 (fun ⟨a, b⟩ => h2.2.2 ⟨b, a⟩) (fun ⟨a, b⟩ => h2.2.1 ⟨b, a⟩) u
    have hex_y : ∃ y : Fin 4, B₂ y = true ∧ B₁ y = false ∧ y ≠ f := by
      have hB1_only : ∀ i, B₁ i = true → i = u ∨ i = x := fun i hi => by
        by_cases hix : i = x
        · exact Or.inr hix
        · exact Or.inl (her_only i (by rw [sErase_ne B₁ hix]; exact hi))
      cases hbu : B₂ u
      · have her2 : 0 < subCard (sErase B₂ f) := by
          cases hbf : B₂ f
          · have : sErase B₂ f = B₂ := by
              funext i; by_cases hif : i = f
              · subst hif; rw [sErase_self, hbf]
              · rw [sErase_ne _ hif]
            rw [this, h2.1]; omega
          · have := subCard_erase_of_true B₂ f hbf; omega
        obtain ⟨y, hy⟩ := exists_true_of_card_pos (sErase B₂ f) her2
        have hyf : y ≠ f := fun h => by subst h; rw [sErase_self] at hy; cases hy
        have hy2 : B₂ y = true := by rwa [sErase_ne B₂ hyf] at hy
        have hy1 : B₁ y = false := by
          cases h' : B₁ y
          · rfl
          · cases hB1_only y h' with
            | inl h => rw [h, hbu] at hy2; cases hy2
            | inr h => rw [h, hx2] at hy2; cases hy2
        exact ⟨y, hy2, hy1, hyf⟩
      · have her2 : subCard (sErase B₂ u) = 1 := by have := subCard_erase_of_true B₂ u hbu; omega
        obtain ⟨y, hy⟩ := exists_true_of_card_pos (sErase B₂ u) (by omega)
        have hyu : y ≠ u := fun h => by subst h; rw [sErase_self] at hy; cases hy
        have hy2 : B₂ y = true := by rwa [sErase_ne B₂ hyu] at hy
        have hyf : y ≠ f := fun h => hnot_both ⟨hbu, h ▸ hy2⟩
        have hy1 : B₁ y = false := by
          cases h' : B₁ y
          · rfl
          · cases hB1_only y h' with
            | inl h => exact absurd h hyu
            | inr h => rw [h, hx2] at hy2; cases hy2
        exact ⟨y, hy2, hy1, hyf⟩
    obtain ⟨y, hy2, hy1, hyf⟩ := hex_y
    refine ⟨y, hy2, hy1, ?_, ?_⟩
    · rw [subCard_insert_erase B₁ hx1 hy1, h1.1]
    · have hmem_ins : ∀ i, sInsert (sErase B₁ x) y i = true → i = y ∨ i = u := fun i hi => by
        by_cases hiy : i = y
        · exact Or.inl hiy
        · rw [sInsert_ne _ hiy] at hi; exact Or.inr (her_only i hi)
      constructor
      · rintro ⟨h0, h3⟩
        cases hmem_ins 0 h0 with
        | inl hy0 =>
          cases hmem_ins 3 h3 with
          | inl hy3 => rw [← hy0] at hy3; cases hy3
          | inr hu3 => exact hyf (by dsimp only [f, partner1]; rw [← hy0, ← hu3])
        | inr hu0 =>
          cases hmem_ins 3 h3 with
          | inl hy3 => exact hyf (by dsimp only [f, partner1]; rw [← hy3, ← hu0])
          | inr hu3 => rw [← hu0] at hu3; cases hu3
      · rintro ⟨h1', h2'⟩
        cases hmem_ins 1 h1' with
        | inl hy1' =>
          cases hmem_ins 2 h2' with
          | inl hy2' => rw [← hy1'] at hy2'; cases hy2'
          | inr hu2 => exact hyf (by dsimp only [f, partner1]; rw [← hy1', ← hu2])
        | inr hu1' =>
          cases hmem_ins 2 h2' with
          | inl hy2' => exact hyf (by dsimp only [f, partner1]; rw [← hy2', ← hu1'])
          | inr hu2 => rw [← hu1'] at hu2; cases hu2

theorem rota_multi_copaving_n2_sharp :
    let Ms : Fin 2 → Matroid (2 * 2) 2 := fun j => if j == 0 then mat2_0 else mat2_1
    (∀ j, (Ms j).isCopaving) ∧
    (∀ j, (Ms j).isLoopless) ∧
    (∀ j r, (Ms j).isBasis (rowSubset r)) ∧
    ¬ ∃ p : Fin 2 → Fin 2 → Fin 2,
        (∀ r, IsBijective (p r)) ∧
        (∀ j, (Ms j).isBasis (colSubset p j)) := by
  intro Ms
  have hrows : ∀ j r, (Ms j).isBasis (rowSubset r) :=
    fin2_cases (fun j => ∀ r, (Ms j).isBasis (rowSubset r))
      (fin2_cases (fun r => mat2_0.isBasis (rowSubset r)) ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩)
      (fin2_cases (fun r => mat2_1.isBasis (rowSubset r)) ⟨rfl, by decide, by decide⟩ ⟨rfl, by decide, by decide⟩)
  have hll : ∀ j, (Ms j).isLoopless := fun j => loopless_of_rows_bases (Ms j) (hrows j)
  have hcop : ∀ j, (Ms j).isCopaving := by
    intro j S hS
    obtain ⟨e, he⟩ := exists_true_of_card_pos S (by omega)
    have hS_only : ∀ i, S i = true → i = e := fun i hi =>
      Classical.byContradiction fun hne => by
        have h1 := subCard_erase_of_true S e he
        have h0 : subCard (sErase S e) = 0 := by omega
        have hf := (subCard_eq_zero_iff _).mp h0 i
        rw [sErase_ne S hne, hi] at hf; cases hf
    let r_other : Fin 2 := if e.val / 2 == 0 then 1 else 0
    refine ⟨sCompl (rowSubset r_other), ?_, ?_⟩
    · change (Ms j).isBasis (sCompl (sCompl (rowSubset r_other)))
      have : sCompl (sCompl (rowSubset r_other)) = rowSubset r_other := by funext i; simp [sCompl]
      rw [this]; exact hrows j r_other
    · intro i hi
      have hie := hS_only i hi; subst hie
      have hcheck : ∀ a : Fin 4, sCompl (rowSubset (if a.val / 2 == 0 then (1 : Fin 2) else 0)) a = true :=
        fin4_cases (fun a : Fin 4 => sCompl (rowSubset (if a.val / 2 == 0 then (1 : Fin 2) else 0)) a = true) rfl rfl rfl rfl
      exact hcheck i
  refine ⟨hcop, hll, hrows, ?_⟩
  rintro ⟨p, hbij, hbas⟩
  have hb0 : mat2_0.isBasis (colSubset p 0) := by simpa [Ms] using hbas 0
  have hb1 : mat2_1.isBasis (colSubset p 1) := by simpa [Ms] using hbas 1
  have hp0_ne : p 0 0 ≠ p 0 1 := fun h => by have := (hbij 0).1 0 1 h; cases this
  have hp1_ne : p 1 0 ≠ p 1 1 := fun h => by have := (hbij 1).1 0 1 h; cases this
  have hcol : ∀ r j, colSubset p j (gridIdx r (p r j)) = true := fun r j => by
    rw [colSubset_gridIdx]; simp
  have h00 := hcol 0 0; have h10 := hcol 1 0
  have h01 := hcol 0 1; have h11 := hcol 1 1
  have hfin2_eq : ∀ x : Fin 2, x = 0 ∨ x = 1 :=
    fin2_cases (fun x => x = 0 ∨ x = 1) (Or.inl rfl) (Or.inr rfl)
  cases hfin2_eq (p 0 0) with
  | inl hp00 =>
    have hp01 : p 0 1 = 1 := by
      cases hfin2_eq (p 0 1) with
      | inl h => exact absurd (hp00.trans h.symm) hp0_ne
      | inr h => exact h
    cases hfin2_eq (p 1 0) with
    | inl hp10 =>
      rw [hp00] at h00; rw [hp10] at h10
      exact hb0.2.1 ⟨h00, h10⟩
    | inr hp10 =>
      have hp11 : p 1 1 = 0 := by
        cases hfin2_eq (p 1 1) with
        | inl h => exact h
        | inr h => exact absurd (hp10.trans h.symm) hp1_ne
      rw [hp01] at h01; rw [hp11] at h11
      exact hb1.2.2 ⟨h01, h11⟩
  | inr hp00 =>
    have hp01 : p 0 1 = 0 := by
      cases hfin2_eq (p 0 1) with
      | inl h => exact h
      | inr h => exact absurd (hp00.trans h.symm) hp0_ne
    cases hfin2_eq (p 1 0) with
    | inl hp10 =>
      have hp11 : p 1 1 = 1 := by
        cases hfin2_eq (p 1 1) with
        | inl h => exact absurd (hp10.trans h.symm) hp1_ne
        | inr h => exact h
      rw [hp01] at h01; rw [hp11] at h11
      exact hb1.2.1 ⟨h01, h11⟩
    | inr hp10 =>
      rw [hp00] at h00; rw [hp10] at h10
      exact hb0.2.2 ⟨h00, h10⟩

end RotaCopaving

#print axioms RotaCopaving.Matroid.copaving_circuit_union_ge
#print axioms RotaCopaving.rota_multi_copaving
#print axioms RotaCopaving.rota_copaving_all_n
#print axioms RotaCopaving.rota_multi_copaving_n2_sharp
