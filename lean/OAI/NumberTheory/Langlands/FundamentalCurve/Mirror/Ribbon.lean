module

public import OAI.NumberTheory.Langlands.ED.Code.Grid

public import OAI.NumberTheory.Langlands.ED.Code.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Families

/-! Abstract elliptic ribbon. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


variable {C : Ac} [Abel C]

structure Ribbon (X : C) where
  tape : ℤ → P → Tape P X

namespace Ribbon

variable {X : C} [Space C] [Phases] [Division] [TorsionData]

structure Law (R : Ribbon X) : Prop where
  deck {d u f} (hf : f ∈ R.tape d u) s {l} (hl : Period l) :
    f (s+l) = multiplier d u l s • f s
  shift {d u f} (hf : f ∈ R.tape d u) a :
    (fun s => f (s+a)) ∈ R.tape d (u+d*a)
  mul {d u f} (hf : f ∈ R.tape d u) {e v g} (hg : g ∈ code e v) :
    (fun s => g s • f s) ∈ R.tape (d+e) (u+v)
  div {d u f} (hf : f ∈ R.tape d u) {a} (hz : f a = 0) :
    ∃ g ∈ R.tape (d-1) (u+a), ∀ s, f s = thetaFn (s-a) • g s

namespace Law

variable [UnaryLaws] {R : Ribbon X} (h : R.Law)
variable {d e : ℤ} {u v : P} {f : P → El X}
include h

lemma grow (hle : d + 2 ≤ e) (s : P) :
    ∃ g : P → K0, g s = 1 ∧ (R.tape d u).routes (R.tape e v) id
      (fun t => Space.scalar _ (g t)) := by
  obtain ⟨g, hg⟩ := eval_surjective (v-u) (t := fun _ : Unit => s) (d := e-d)
    (fun _ _ _ => rfl) (by rw [Fintype.card_unit]; omega) 1
  exact ⟨g, congrFun hg (), fun _ hf => by simpa using h.mul hf g.property⟩

lemma zero (hf : f ∈ R.tape d u) (hz : ∀ᶠ s in gen, f s = 0) : f = 0 := by
  obtain ⟨D, hD⟩ := (R.tape (d+2) 0).detect
  have : ∀ᶠ a in gen, ∀ s ∈ D, f (s+a) = 0 :=
    (Filter.eventually_all_finite D.finite_toSet).mpr (fun s _ => by
      simpa [add_comm s] using (gen_add s).eventually hz)
  obtain ⟨a, ha⟩ := this.exists
  funext t
  obtain ⟨g, h1, hg⟩ := h.grow (u:=u+d*a) (v:=0) (le_refl (d+2)) (t-a)
  obtain ⟨x, hx⟩ := hg _ (h.shift hf a)
  simp only [id, Space.scalar_apply] at hx
  have : x = 0 := hD x 0 (fun s hs => by
    simpa [Tape.read, ha s hs] using congrFun hx s)
  simpa [this, h1] using (congrFun hx (t-a)).symm

lemma theta (d u a) :
    (R.tape (d-1) (u+a)).routes (R.tape d u) id
      (fun s => Space.scalar _ (thetaFn (s-a))) := by
  intro f hf
  simpa [sub_eq_add_neg] using h.mul hf (theta_shift (-a))

variable [TorsionLaws]

lemma theta_monic (d u a) : (h.theta d u a).enc.Monic := by
  apply Tape.routes.monic
  intro f hf hz
  apply h.zero hf
  filter_upwards [(gen_add (-a)).eventually gen_not_period] with s hs
  have ht : thetaFn (s-a) ≠ 0 := by simpa [TorsionLaws.zero_iff, sub_eq_add_neg] using hs
  simpa [ht] using hz s

lemma divFamily {Y : C} {g : P → Mor Y X} (hg : (R.tape d u).has g) {a}
    (hz : ∀ y, g a y = 0) :
    ∃ f, (R.tape (d-1) (u+a)).has f ∧ ∀ s y, g s y = thetaFn (s-a) • f s y := by
  obtain ⟨m, rfl⟩ := hg.lift
  have : m.range ≤ (h.theta d u a).enc.range := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := h.div (hg y) (hz y)
    exact ⟨x, (R.tape d u).read_injective (funext fun s => by
      rw [Tape.routes.enc_read]; simpa [Tape.read] using (hx s).symm)⟩
  obtain ⟨n, rfl⟩ := (h.theta_monic ..).exists_lift m this
  exact ⟨_, Tape.has.comp (Tape.has_val _) n, fun s y => by simp⟩


end Law
end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
