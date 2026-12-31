module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Target

/-!
# Two-color refinement

Select finer colors so that in the relevant time window only degree n
forward transitions survive. Keep *all* degree n hits and all J. Use an
auxiliary degree gate, later supplied by cyclotomy away from q.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open Set Classical

variable {S : OpenSubgroup (AbsGal ℚ)} {q : Nat.Primes}

lemma deg_zero {w} : Deg q 0 w ↔ w ∈ AbsGal.inertia ℚ_[q.val] := by
  rw [Deg, Nat.cast_zero, neg_zero, AbsGal.mem_inertia]
  rfl

lemma Deg.diff {j w w'} (h : Deg q j w) (h' : Deg q j w') :
    w⁻¹*w' ∈ AbsGal.inertia ℚ_[q.val] := by
  rw [AbsGal.mem_inertia, map_mul, map_inv,
    Multiplicative.toAdd.injective (h.trans h'.symm), inv_mul_cancel]

lemma lc_of_invar {G X : Type} [Group G] [TopologicalSpace G] [ContinuousMul G]
    (U : OpenSubgroup G) {f : G → X} (h : ∀ k ∈ U, ∀ g, f (k*g) = f g) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_exists_open]
  intro g
  refine ⟨{x | x*g⁻¹ ∈ U}, U.isOpen.preimage (continuous_id.mul continuous_const),
    by simp, fun x hx => ?_⟩
  simpa using h _ hx g

structure Gate (q : Nat.Primes) (k : ℕ) where
  N : OpenSubgroup (AbsGal ℚ)
  normal : N.toSubgroup.Normal
  mem (α : ClosureHom ℚ ℚ_[q.val]) {i w} : Deg q i w → i ≤ k →
    (α.galMap w ∈ N ↔ i = 0)
  diff (α β : ClosureHom ℚ ℚ_[q.val]) {i j w v} :
    Deg q i w → Deg q j v → i+j ≤ k →
    ((α.galMap w)⁻¹ * β.galMap v ∈ N ↔ i = j)
  sum (α β : ClosureHom ℚ ℚ_[q.val]) {i j w v} :
    Deg q i w → Deg q j v → i+j ≤ k →
    (α.galMap w * β.galMap v ∈ N ↔ i+j = 0)

class GateAPI : Prop where
  gate (q : Nat.Primes) (k : ℕ) : Nonempty (Gate q k)

namespace Target

open Langlands

variable (t : Target S q)

lemma sigma_out : t.σ ∉ t.U := t.outside

instance normal_U : t.U.toSubgroup.Normal :=
  have := t.normal
  Subgroup.normal_comap _

lemma mark_basic : t.mark.Basic := by
  have h (k) (hk : k ∈ t.U) (g) : t.mark.tax (k*g) = t.mark.tax g := by
    have he : k*g ∈ t.U ↔ g ∈ t.U := t.U.toSubgroup.mul_mem_cancel_left hk
    unfold mark; dsimp only; exact if_congr he rfl rfl
  refine ⟨t.normal, t.le, t.l_pos, t.n_pos, ?_, lc_of_invar _ h, fun hk => h _ hk⟩
  intro g; unfold mark; dsimp; split <;> positivity

lemma mem_J (α : ClosureHom ℚ ℚ_[q.val]) (w) :
    w ∈ t.J ↔ Deg q 0 w ∧ t.split.loc α w ∈ t.U := by
  rw [deg_zero]
  exact t.mark_basic.mem_J q α w

/-- Refined subgroup and incidence table up to a degree bound k ≥ n. -/
structure Cut (k : ℕ) where
  bound : t.n ≤ k
  V : OpenSubgroup S
  normal : V.toSubgroup.Normal
  le : V ≤ t.U
  table (α) {j w} : Deg q j w → j ≤ k →
    let h := t.split.loc α w
    (h ∈ V ↔ j = 0 ∧ w ∈ t.J) ∧
      (t.σ⁻¹ * h ∈ V ↔ j = t.n ∧ t.Hit h) ∧
      h * t.σ ∉ V

lemma cut [GateAPI] (k : ℕ) (hk : t.n ≤ k) : Nonempty (t.Cut k) := by
  obtain ⟨G⟩ := GateAPI.gate q (t.n + k)
  let L := G.N.comap S.subtypeₜ.toMonoidHom continuous_subtype_val
  have := G.normal
  have : L.toSubgroup.Normal := Subgroup.normal_comap _
  refine ⟨hk, t.U ⊓ L, ?_, inf_le_left, ?_⟩
  · change (t.U.toSubgroup ⊓ L.toSubgroup).Normal
    infer_instance
  intro α j w hw hj h
  have hL : h ∈ L ↔ j = 0 := G.mem α hw (by omega)
  have hd : t.σ⁻¹*h ∈ L ↔ t.n = j := G.diff t.α α t.deg hw (by omega)
  have hs : h*t.σ ∈ L ↔ j+t.n = 0 := G.sum α t.α hw t.deg (by omega)
  constructor
  · rw [mem_J t α]
    change (h ∈ t.U ∧ h ∈ L) ↔ _
    rw [hL, and_comm]
    exact and_congr_right (fun hj => (and_iff_right (hj ▸ hw)).symm)
  constructor
  · exact and_comm.trans (and_congr_left' (hd.trans eq_comm))
  · intro hf; have := hs.mp hf.2; have := t.n_pos; omega

namespace Cut
variable {t} {k : ℕ} (C : t.Cut k)

/-- Second color. -/
def Lit (g : S) : Prop := t.σ⁻¹ * g ∈ C.V

def Colored (g : S) : Prop := g ∈ C.V ∨ C.Lit g

lemma outside {g} (hg : C.Lit g) : g ∉ t.U := by
  intro h
  exact t.sigma_out (by simpa using t.U.mul_mem h (t.U.inv_mem (C.le hg)))

lemma disjoint {g} (hg : C.Lit g) : g ∉ C.V := fun h => C.outside hg (C.le h)

lemma lit_mul {h : S} (hh : h ∈ C.V) (g) : C.Lit (h*g) ↔ C.Lit g := by
  unfold Lit
  rw [show t.σ⁻¹ * (h*g) = (t.σ⁻¹*h*t.σ)*(t.σ⁻¹*g) by simp [mul_assoc]]
  exact C.V.toSubgroup.mul_mem_cancel_left (C.normal.conj_mem' _ hh _)

lemma touch (α) {w j} (hw : Deg q j w) (hj : j ≤ k) :
    let h := t.split.loc α w
    ∀ g, C.Colored g → C.Colored (h*g) →
      (j = 0 ∧ w ∈ t.J) ∨ (j = t.n ∧ t.Hit h ∧ g ∈ C.V) := by
  intro h g
  obtain ⟨zero, fwd, rev⟩ := C.table α hw hj
  rintro (a|a) (b|b)
  · exact Or.inl (zero.mp ((C.V.toSubgroup.mul_mem_cancel_right a).mp b))
  · unfold Lit at b; rw [← mul_assoc] at b
    have e := fwd.mp ((C.V.toSubgroup.mul_mem_cancel_right a).mp b)
    exact Or.inr ⟨e.1, e.2, a⟩
  · exact (rev (by simpa [mul_assoc] using C.V.mul_mem b (C.V.inv_mem a))).elim
  · have c : t.σ⁻¹*h*t.σ ∈ C.V := by
      simpa [mul_assoc] using C.V.mul_mem b (C.V.inv_mem a)
    have : h ∈ C.V := by simpa [← mul_assoc] using C.normal.conj_mem _ c t.σ
    exact Or.inl (zero.mp this)

lemma loc_mem (α) {w} (hw : w ∈ t.J) : t.split.loc α w ∈ C.V :=
  (C.table α ((t.mem_J α w).mp hw).1 (Nat.zero_le _)).1.mpr ⟨rfl, hw⟩

lemma lit_of_hit (α) {w} (hw : Deg q t.n w) (hh : t.Hit (t.split.loc α w))
    {g} (hg : g ∈ C.V) : C.Lit (t.split.loc α w * g) := by
  rw [Lit, ← mul_assoc]
  exact C.V.mul_mem ((C.table α hw C.bound).2.1.mpr ⟨rfl, hh⟩) hg

end Cut
end Target

namespace ProbeData
variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {d : ProbeData ι S}
    {t : Target S q}

lemma Viable.agree_one (ht : d.Viable t) {g} (hg : g ∈ t.U) :
    d.x g = d.x 1 ∧ d.y g = d.y 1 := by
  have h := ht.fixed g hg
  exact ⟨by simpa using h.1 1, by simpa using h.2 1⟩

lemma Viable.agree_hit (ht : d.Viable t) {h} (hh : t.Hit h) :
    d.x h = d.x t.σ ∧ d.y h = d.y t.σ := by
  have f := ht.fixed _ (t.normal_U.mem_comm hh)
  exact ⟨by simpa using f.1 t.σ, by simpa using f.2 t.σ⟩

lemma Viable.agree_hit_mul (ht : d.Viable t) {h g} (hh : t.Hit h) (hg : g ∈ t.U) :
    d.x (h*g) = d.x t.σ ∧ d.y (h*g) = d.y t.σ :=
  ht.agree_hit (by rw [Target.Hit, ← mul_assoc]; exact t.U.mul_mem hh hg)

lemma Viable.transition (ht : d.Viable t) (α) {w} (hw : Deg q t.n w)
    (hh : t.Hit (t.split.loc α w)) {g} (hg : g ∈ t.U) :
    d.Transition g (t.split.loc α w) := by
  have h := ht.hit α hw hh
  simpa only [Transition, Incidence, mul_one,
    (ht.agree_one hg).1, (ht.agree_one hg).2,
    (ht.agree_hit hh).1, (ht.agree_hit hh).2,
    (ht.agree_hit_mul hh hg).1, (ht.agree_hit_mul hh hg).2] using h

end ProbeData
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
