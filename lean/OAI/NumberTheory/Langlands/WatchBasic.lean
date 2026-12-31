module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Domain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.FundamentalCurve.Probe
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.Tactic.Linarith

/-!
# Monotonicity on subobjects and defect bounds

For any reading normalized up to scale on bundles.
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} {X Y : R.C} {a : R.C → ℝ} {c : ℝ}


theorem ArithmeticIntersections.Arith.Watch.regular (w : Watch R) : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.IsProbe w.read w.scale :=
  ⟨_root_.OAI.NumberTheory.Langlands.FundamentalCurve.isReading (len _) w.rightExact, w.rank_bundle⟩

namespace FundamentalCurve.IsProbe

variable (r : IsProbe a c)
include r

theorem sub_bundle [IsBundle Y] (U : Sb Y) : a U.obj ≤ a Y := by
  rw [r.bundle, r.bundle]
  apply mul_le_mul_of_nonneg_left _ r.weight_nonneg
  rw [R.rk_exact U.short]
  exact le_add_of_nonneg_right (R.rk_nonneg _)


theorem monic_le {f : Mor X Y} (hf : f.Monic) : a X ≤ a Y := by
  obtain ⟨B, p, hb, hp⟩ := R.cover' Y
  have : IsBundle B := ⟨hb⟩
  let U := p.pull f.range
  obtain ⟨g, hg⟩ := hf.exists_lift (U.incl ≫ₐ p)
    (by rw [Mor.range_seq, Sb.range_incl, Mor.push_le_iff])
  have epi : g.Epic := by
    rw [Mor.epic_iff_range]
    apply hf.push_injective
    rw [← Mor.range_seq, hg, Mor.push_top, Mor.range_seq, Sb.range_incl]
    exact hp.push_pull _
  have ker : U.incl.push g.ker = p.ker := by
    rw [← hf.ker_seq (f := g), hg, Mor.ker_seq, Mor.push_pull, Sb.range_incl]
    exact inf_eq_left.mpr (p.ker_le_pull _)
  have h₁ := r.read.rk_add g.exact_ker epi
  have k : ExactA (g.ker.incl ≫ₐ U.incl) p :=
    ExactA.iff_range.mpr (by rw [Mor.range_seq, Sb.range_incl, ker])
  have h₂ := r.read.rk_add k hp
  linarith [r.sub_bundle U, r.read.rk_seq_le_left g.ker.incl U.incl]


theorem ker_le (f : Mor X Y) : a f.ker.quot ≤ a Y := by
  rw [r.read.iso f.quotKerIsoRange]
  exact r.monic_le f.range.incl_monic

theorem pull_le (f : Mor X Y) (V : Sb Y) : a (f.pull V).quot ≤ a V.quot := by
  simpa only [Mor.ker_seq, Sb.ker_proj] using r.ker_le (f ≫ₐ V.proj)

theorem quot_anti {U V : Sb X} (h : U ≤ V) : a V.quot ≤ a U.quot :=
  r.read.epic_le (Sb.quotOfLE_epic h)

theorem inf_le (U V : Sb X) : a (U ⊓ V).quot ≤ a U.quot + a V.quot := by
  rw [← r.read.bip]
  simpa only [bip.ker_lift, Sb.ker_proj] using r.ker_le (bip.lift U.proj V.proj)

theorem rk_le_range (f : Mor X Y) : rkArrow a f ≤ a f.range.obj := by
  rw [← r.read.rk_range]
  exact r.read.rk_le_src _

theorem tower (U V : Sb X) :
    a V.quot ≤ a U.quot + a (U.incl.pull V).quot := by
  have h₁ := r.rk_le_range (U.incl ≫ₐ V.proj)
  rw [← r.read.iso (U.incl ≫ₐ V.proj).quotKerIsoRange, Mor.ker_seq, Sb.ker_proj] at h₁
  have h₂ : rkArrow a U.incl + rkArrow a V.proj ≤ rkArrow a (U.incl ≫ₐ V.proj) + a X := by
    obtain ⟨_, _, F, l, hF, rfl⟩ := r.read
    simp only [rkArrow_read l hF, AF.map_seq]
    exact l.le_rk_seq_add ..

  rw [r.read.rk_incl, r.read.rk_epic V.proj_epic] at h₂
  linarith

variable {A B C : R.Bundle} {f : Mor A.gen B.gen}

theorem defect_add {g} (hf : A.Rat B f) (hg : A.Rat B g) :
    A.obsDefect B a (f+g) ≤ A.obsDefect B a f + A.obsDefect B a g :=
  (r.quot_anti (hf.inf_le_domain_add hg)).trans (r.inf_le ..)

theorem defect_seq {g} (hf : A.Rat B f) (hg : B.Rat C g) :
    A.obsDefect C a (f ≫ₐ g) ≤ A.obsDefect B a f + B.obsDefect C a g := by
  apply (r.tower (A.domain B f) (A.domain C (f ≫ₐ g))).trans
  rw [hf.pull_domain_seq hg hf.roof_eval]
  exact add_le_add le_rfl (r.pull_le ..)

theorem obsRank_le (hf : A.Rat B f) :
    A.obsRank B a f ≤ c * (len R.G).rk f := by
  have h := r.read.rk_le_src (A.im B f).incl
  rw [r.read.rk_incl, r.bundle (A.im B f).obj, ← B.rank_fiber, hf.fiber_im] at h
  exact h


end FundamentalCurve.IsProbe

namespace ArithmeticIntersections.Arith.Bundle.Rat

variable {A B : R.Bundle} {f : Mor A.gen B.gen}

private theorem ker_pull :
    (A.map (A.bip B) bip.inl).pull f.graph = f.ker := by
  ext x
  simp
  rw [Mor.mem_graph]; simp

theorem ker (hf : A.Rat B f) : A.Rational f.ker :=
  ker_pull ▸ hf.rational.pull _ _

theorem ker_le_domain (hf : A.Rat B f) : A.sat f.ker ≤ A.domain B f := by
  rw [← ker_pull, hf.rational.sat_pull]
  rintro x hx
  exact ⟨bip.inl.act x, hx, by simp⟩

end ArithmeticIntersections.Arith.Bundle.Rat

namespace FundamentalCurve.IsProbe

variable (r : IsProbe a c)
include r
variable {A B : R.Bundle} {f : Mor A.gen B.gen}

theorem defect_le (hf : A.Rat B f) :
    A.obsDefect B a f ≤ c * (len R.G).rk f := by
  apply (r.quot_anti hf.ker_le_domain).trans
  have : IsBundle (A.sat f.ker).quot := hf.ker.isSat.2
  rw [r.bundle]
  suffices R.rk (A.sat f.ker).quot = (len R.G).rk f from this ▸ le_rfl
  have h := R.rk_exact (A.sat f.ker).short
  rw [← A.rank_fiber, hf.ker.fiber_sat, ← A.rank_eq_rk] at h
  exact add_left_cancel (h.symm.trans ((len R.G).ker_add_rk f).symm)


theorem defect_integral (hf : A.Integral B f) : A.obsDefect B a f = 0 := by
  have h := r.read.rk_incl (⊤ : Sb A.obj)
  rw [r.read.rk_epic (by rw [Mor.epic_iff_range, Sb.range_incl])] at h
  rw [Bundle.obsDefect, hf.domain_eq_top]
  exact (sub_eq_self.mp h.symm)

theorem strictAt (hf : A.Integral B f) : A.StrictAt B a f :=
  ⟨hf.rat, r.defect_integral hf⟩

end FundamentalCurve.IsProbe

namespace ArithmeticIntersections.Arith.Bundle.StrictAt

variable {A B C : R.Bundle} {f : Mor A.gen B.gen}

theorem neg (hf : A.StrictAt B a f) : A.StrictAt B a (-f) :=
  ⟨hf.rat.neg, by rw [obsDefect, hf.rat.domain_neg]; exact hf.eq⟩

variable (r : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.IsProbe a c)
include r

theorem add {g} (hf : A.StrictAt B a f) (hg : A.StrictAt B a g) :
    A.StrictAt B a (f+g) :=
  ⟨hf.rat.add hg.rat, le_antisymm
    ((r.defect_add hf.rat hg.rat).trans (by rw [hf.eq, hg.eq, zero_add]))
    (r.read.nonneg _)⟩

theorem seq {g} (hf : A.StrictAt B a f) (hg : B.StrictAt C a g) :
    A.StrictAt C a (f ≫ₐ g) :=
  ⟨hf.rat.seq hg.rat, le_antisymm
    ((r.defect_seq hf.rat hg.rat).trans (by rw [hf.eq, hg.eq, zero_add]))
    (r.read.nonneg _)⟩


end ArithmeticIntersections.Arith.Bundle.StrictAt

namespace FundamentalCurve.Spectator

variable {A B : R.Bundle} {f : Mor A.gen B.gen}
variable (s : Spectator a) (r : IsReading a)
include s r


theorem defect_wr (hf : A.Rat B f) (V : R.Bundle) :
    (A.tensor V).obsDefect (B.tensor V) a (f ▷ₐ V.gen) =
      A.obsDefect B a f * R.rk V.obj := by
  rw [Bundle.obsDefect, hf.domain_wr,
    r.iso ((R.exact_right _).rightExact.quotComp_isIso _).iso]
  exact s _ _

theorem obsRank_wr (hf : A.Rat B f) (V : R.Bundle) :
    (A.tensor V).obsRank (B.tensor V) a (f ▷ₐ V.gen) =
      A.obsRank B a f * R.rk V.obj := by
  rw [Bundle.obsRank, hf.im_wr,
    r.iso ((R.exact_right _).rightExact.quotComp_isIso _).iso,
    Bundle.obsRank, sub_mul]
  apply congrArg₂ (· - ·) <;> exact s _ _

theorem strict_wr (hf : A.StrictAt B a f) (V : R.Bundle) :
    (A.tensor V).StrictAt (B.tensor V) a (f ▷ₐ V.gen) :=
  ⟨hf.rat.wr _, by rw [s.defect_wr r hf.rat, hf.eq, zero_mul]⟩


theorem defect_wl (hf : A.Rat B f) (V : R.Bundle) :
    (V.tensor A).obsDefect (V.tensor B) a (V.gen ◁ₐ f) =
      A.obsDefect B a f * R.rk V.obj := by
  rw [Bundle.obsDefect, hf.domain_wl,
    r.iso ((R.exact_left _).rightExact.quotComp_isIso _).iso]
  rw [mul_comm]; exact s.left r _ _

theorem obsRank_wl (hf : A.Rat B f) (V : R.Bundle) :
    (V.tensor A).obsRank (V.tensor B) a (V.gen ◁ₐ f) =
      A.obsRank B a f * R.rk V.obj := by
  rw [Bundle.obsRank, hf.im_wl,
    r.iso ((R.exact_left _).rightExact.quotComp_isIso _).iso,
    Bundle.obsRank, sub_mul]
  apply congrArg₂ (· - ·) <;> rw [mul_comm] <;> exact s.left r _ _

theorem strict_wl (hf : A.StrictAt B a f) (V : R.Bundle) :
    (V.tensor A).StrictAt (V.tensor B) a (V.gen ◁ₐ f) :=
  ⟨hf.rat.wl _, by rw [s.defect_wl r hf.rat, hf.eq, zero_mul]⟩


theorem strict_tensor {C D : R.Bundle} {g : Mor C.gen D.gen}
    (hf : A.StrictAt B a f) (hg : C.StrictAt D a g) :
    (A.tensor C).StrictAt (B.tensor D) a (f ⊗ₐ g) := by
  rw [← wr_seq_wl]
  exact (s.strict_wr r hf _).seq (s.probe r) (s.strict_wl r hg _)
