module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Visit
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.MeshMore

/-! Facts about visits, including arithmetic lifts to modest coefficients. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {f : Farm P U} {y : f.State}

lemma Farm.Fit.valid (h : f.Fit) {v : Visit y} (hv : v.Good) :
    v.cal.Valid where
  large := f.lim_k
  eventually := by
    filter_upwards [show ∀ᶠ i in U.f, _ from hv, h.often, f.den,
      f.lim_k.eventually (eventually_gt_atTop 0)] with i good fit den pos
    exact ⟨⟨fit.valid, pos, den⟩, good.1, good.2⟩

lemma Farm.Fit.dry (h : f.Fit) (y : f.State) (B : I → Box) :
    (f.dry y B).Good := by
  filter_upwards [h.often] with i hi using
    ⟨(f i).g.scene_sound hi.sound.toSlotLaw _,
      (hi.sound.slot_rank _).mpr (box_mass_pos ..)⟩

namespace Visit

variable (v : Visit y)

lemma eventually_all {q : v.cal.Pane → Prop} :
    (∀ᶠ z in v.cal.all, q z) ↔ (∀ᶠ i in U.f, ∀ a, q ⟨i, a⟩) :=
  Calendar.eventually_all _

lemma tends : Tendsto Sigma.fst v.cal.all U.f :=
  tendsto_comap

lemma modest : ∀ᶠ i in U.f, ∀ c, P.Coeff (f i).m 1 c → (v.date i).Modest c := by
  filter_upwards [f.large, f.den] with i hi d c hc using ⟨_, d, (f i).coeff_one hi hc⟩

lemma modest_zero (i) : (v.date i).Modest 0 :=
  ⟨1, Noise.den_one _, ⟨by simp, by simp; exact isIntegral_zero, fun σ => by simpa using (Noise.bound_pos _).le⟩⟩

lemma modest_one (i) : (v.date i).Modest 1 :=
  ⟨1, Noise.den_one _, ⟨by simp, by simp; exact isIntegral_one, fun σ => by simpa using Noise.one_le_bound _⟩⟩

/-- Scalar factor of a row, at the given true time. -/
def factor (b : Ori) (a : v.Addr) (t : v.cal.Pane → ℝ) (z : v.cal.Pane) : ℂ :=
  P.fac (f z.1).m b (t z) ((f z.1).stamp (a z.1 z.2))

lemma lim_factor (b : Ori) {a : v.Addr} {t : v.cal.Pane → ℝ}
    (h : ∀ᶠ z in v.cal.all, Packet.mesh (f z.1).m (t z) ((f z.1).stamp (a z.1 z.2))) :
    Tendsto (v.factor b a t) v.cal.all (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _)
    ?_ (f.lim_eta.comp v.tends))
  filter_upwards [h, v.tends.eventually f.ready] with z hz ready
  simpa only [factor, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Function.comp_apply] using ready.fac_mesh b hz

end Visit

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
