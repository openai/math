module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Blend
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local

/-!
# Warmth for total fee by blend
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk

open scoped Ac
open FundamentalCurve Shadow

variable {C : Ac.{0}} [Tensor C] {S : Scope C} {k : Type} [Field k]

variable {D : S.Desk k} {n : ℕ} {r : S.Flares n}

abbrev obj (D : S.Desk k) (w : D.pool.Word) := w.objAt (C := S.cat) Subtype.val

namespace Fits
variable {b : S.Beam} (h : D.Fits b) {w : D.pool.Word} {f : S.A (D.obj w) (D.obj w)}
include h

lemma cover (x : D.m.R) :
    ∃ w, ∃ g : S.A (D.obj w) (D.obj w), D.put w g = x :=
  h.good.toSound.cover x

lemma rat : (D.s b).rat (D.put w f) ↔ b.rat f := (h.good.pres w).rat_iff

lemma height (hf : b.rat f) :
    (D.s b).height (D.put w f) = b.height f * (S.sys.mass (D.obj w))⁻¹ := by
  erw [← (b.dress D.scalar).size]
  exact (h.good.pres w).height hf

lemma rank : (D.s b).rank (D.put w f) = S.rank f * (S.sys.mass (D.obj w))⁻¹ := by
  erw [← (b.dress D.scalar).size]
  exact (h.good.pres w).rank _

end Fits

namespace Family
variable (h : D.Family r)
include h

lemma rank (i) (x : D.m.R) : (D.s (r.beam i)).rank x = (D.s r.total).rank x := by
  obtain ⟨w,f,rfl⟩ := h.all.cover x
  rw [(h.fit i).rank, h.all.rank]

lemma rat (i) {x : D.m.R} (hx : (D.s r.total).rat x) : (D.s (r.beam i)).rat x := by
  obtain ⟨w,f,rfl⟩ := h.all.cover x
  exact (h.fit i).rat.mpr (r.rat.mp (h.all.rat.mp hx) i)

lemma total {x : D.m.R} (hx : (D.s r.total).rat x) :
    (D.s r.total).height x = ∑ i, (D.s (r.beam i)).height x := by
  obtain ⟨w,f,rfl⟩ := h.all.cover x
  have hf := h.all.rat.mp hx
  rw [h.all.height hf, r.height hf, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => ((h.fit i).height (r.rat.mp hf i)).symm

private lemma blend :
    (D.meter r.total).Blend (fun i => D.meter (r.beam i)) where
  regular := h.all.regular
  rat := h.rat
  total := h.total
  regular' i := (h.fit i).regular
  carries' i := (h.warm i).carries

variable {R : Type} [CommRing R] [Algebra k R]

omit h in
private lemma strict (i) {X Y} {f : S.A X Y} (hf : r.total.score.Strict f) :
    (r.beam i).score.Strict f :=
  ⟨r.rat.mp hf.rat i, fun p => isEmptyElim p⟩

omit h in
private lemma corner (i) {X Y : S.cat} {c : Corner X Y}
    (hc : c.Valid (fun _ _ => r.total.score.Strict)) :
    c.Valid (fun _ _ => (r.beam i).score.Strict) :=
  ⟨strict i hc.i, strict i hc.p⟩

lemma forks (i) {ρ σ τ : R →ₐ[k] D.m.R} {a}
    (hf : (D.F r.total).Forks (D.s r.total) ρ a σ τ) :
    (D.F (r.beam i)).Forks (D.s (r.beam i)) ρ a σ τ := by
  rcases hf with hf|hf
  · refine Or.inl ⟨?_,hf.sparse⟩
    intro t
    obtain ⟨B,f,ht,hρ,hk,hv,hx⟩ := hf.joint t
    exact ⟨⟨B.u, B.v, B.w, B.ker, B.quot, B.total⟩,
      f, ht, hρ, hk, ⟨corner i hv.ker, corner i hv.quot⟩, hx⟩
  · right; rw [h.rank]; exact hf

theorem warmth : D.Warm r.total where
  carries := h.blend.carries
  heats := by
    intro R H _ _ P ρ hr hz hn hf
    have eq : (fun g => (Reading.fixed (ρ g)).price (D.meter r.total)) =
        (fun g => ∑ i, (Reading.fixed (ρ g)).price (D.meter (r.beam i))) :=
      funext fun g => h.blend.price (Reading.ok_fixed (hr g))
    rw [eq]
    refine Measured.GoodHeat.sum .univ
      (fun i g => (Reading.fixed (ρ g)).price (D.meter (r.beam i))) fun i _ => ?_
    exact (h.warm i).heats P ρ (fun g x => h.rat i (hr g x))
      (fun g x => (hz g x).trans (h.rank i _).symm) hn (fun g a => h.forks i (hf g a))

end Family

end OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Desk
