module

public import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Process
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Take

/-!
# Scanning paid packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

open MatrixVolume MatrixVolume.Process
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable (L : Meter M P)
variable {z : Machine P} {d : Loom P z.A} {k : ℕ}

abbrev PaidSlots (k : ℕ) (σ : Bool) (B : ℕ) := Fin k × Fin (if σ then B else 1)

def payment (σ : Bool) (r : M.Sq Unit) (B j : ℕ) : Portion M :=
  if σ then .inr (0,exitLength M.a (M.strip r) B j) else .inl r

lemma payment_pos {σ : Bool} {r : M.Sq Unit} (hr : M.PD r) {B : ℕ}
    (f : PaidSlots k σ B ≃ d.pos) {u : d.pos → Portion M}
    (hu : ∀ i j, u (f (i,j)) = payment σ r B j.val)
    (x t v) (hx : u x = .inr (t,v)) : t < v := by
  obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective x
  rw [hu] at hx
  cases σ
  · cases hx
  · injection hx with h
    injection h with ht hv
    rw [← ht, ← hv]
    exact exitLength_pos ((M.pos_strip _).mpr hr) M.a j.isLt

variable {σ : Bool} {B : ℕ}

def Found (f : PaidSlots k σ B ≃ d.pos) {n} (i : Fin k)
    (x : L.Fringe (z.take d) n) : Prop :=
  ∃ j, x.1 = z.surplus d (f (i,j))

private lemma scan {u : d.pos → Portion M} (n : ℕ)
    (f : PaidSlots k σ B ≃ d.pos) {r : M.Sq Unit}
    (hs : ∀ i, L.spread (d.lab i).stamp = !σ)
    (hu : ∀ i j, u (f (i,j)) = payment σ r B j.val) :
    ∃ (m : ℕ) (g : Fin k × Fin m ↪ L.Fringe (z.take d) n),
      (∀ i x, Found L f i x ↔ ∃ j, g (i,j) = x) ∧
      ∀ i j, L.amount z d u n (g (i,j)) = exitLength M.a (M.strip r) m j.val := by
  have hc (x) : counts (L.flags (z.take d)) n (z.surplus d x) =
      if σ then 1 else n := by
    have ht : L.flags (z.take d) (z.surplus d x) = !σ := hs x
    unfold counts
    rw [ht]
    cases σ <;> rfl
  have hin : Function.Injective (z.surplus d) :=
    fun _ _ h => Sum.inr.inj (Sum.inr.inj h)
  cases σ with
  | false =>
    let y (i : Fin k) := f (i,(0 : Fin 1))
    let g (x : Fin k × Fin n) : L.Fringe (z.take d) n :=
      ⟨z.surplus d (y x.1), finCongr (hc _).symm x.2⟩
    have hg : Function.Injective g := by
      intro x y h
      apply Prod.ext
      · exact (Prod.mk.inj (f.injective (hin (congrArg Sigma.fst h)))).1
      · exact Fin.ext (congrArg (fun z => z.2.val) h)
    refine ⟨n,⟨g,hg⟩,?_,?_⟩
    · intro i x
      constructor
      · obtain ⟨a,t⟩ := x
        rintro ⟨j,h⟩
        change Fin 1 at j
        obtain rfl := (Subsingleton.elim 0 j)
        change a = _ at h
        subst a
        exact ⟨finCongr (hc _) t, rfl⟩
      · rintro ⟨j,rfl⟩
        exact ⟨(0 : Fin 1),rfl⟩
    · intro i j
      change (u (f (i,(0 : Fin 1)))).size n j = _
      rw [hu]
      rfl
  | true =>
    let g (x : Fin k × Fin B) : L.Fringe (z.take d) n :=
      ⟨z.surplus d (f x), finCongr (hc _).symm (0 : Fin 1)⟩
    have hg : Function.Injective g :=
      fun _ _ h => f.injective (hin (congrArg Sigma.fst h))
    refine ⟨B,⟨g,hg⟩,?_,?_⟩
    · intro i x
      constructor
      · obtain ⟨a,t⟩ := x
        rintro ⟨j,h⟩
        change a = _ at h
        subst a
        refine ⟨j,congrArg (Sigma.mk _) ?_⟩
        exact (finCongr (hc _)).injective (Subsingleton.elim (α := Fin 1) _ _)
      · rintro ⟨j,rfl⟩
        exact ⟨j,rfl⟩
    · intro i j
      change (u (f (i,j))).size n 0 = _
      rw [hu]
      exact sub_zero _

lemma invoice {u : d.pos → Portion M} {n : ℕ}
    (f : PaidSlots k σ B ≃ d.pos) {r : M.Sq Unit} {b : ℝ}
    (hs : ∀ i, L.spread (d.lab i).stamp = !σ)
    (hu : ∀ i j, u (f (i,j)) = payment σ r B j.val)
    (h : ∀ {m : ℕ} (g : Fin k × Fin m ↪ L.Fringe (z.take d) n),
      (∀ i x, Found L f i x ↔ ∃ j, g (i,j) = x) →
      due L.V M.a (L.sheetAt (z.take d) n) (flattened g) (wage M.a (M.strip r) k m) ≤ b) :
    L.Invoice z d u b n := by
  obtain ⟨m,g,hg,hw⟩ := scan L n f hs hu
  refine ⟨_, flattened g, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨t,rfl⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
      rw [flattened_apply]
      obtain ⟨_,h⟩ := (hg _ _).mpr ⟨j,rfl⟩
      exact ⟨_,h⟩
    · rintro ⟨i,he⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := f.surjective i
      obtain ⟨t,rfl⟩ := (hg i x).mp ⟨j,he⟩
      exact ⟨_, flattened_apply g i t⟩
  · have he : (fun t => L.amount z d u n (flattened g t)) = wage M.a (M.strip r) k m := by
      funext t
      obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
      rw [flattened_apply, wage_packet, hw]
    specialize h g hg
    rw [← he] at h
    exact h

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet
