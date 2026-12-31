module

public import OAI.NumberTheory.Langlands.LMS.Stage.Tests
public import OAI.NumberTheory.Langlands.LMS.Stage.Candidate.Ultra
import OAI.NumberTheory.Langlands.LMS.LimitGauge
import OAI.NumberTheory.Langlands.LMS.Gauges
import OAI.NumberTheory.Langlands.LMS.LimitBasic
import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionJump
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Positive saturation for candidates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.Candidate
open EN Filter _root_.Topology

variable {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n}
  {I : Type} {u : Ultrafilter I} {ks : I → Candidate S} {k : Candidate S}

namespace UL
variable (U : UL u ks k)

abbrev row (p) (A : Row C) := (U.L.site p).row (U.track.row A)

def Pad (xs : ∀ i, (ks i).TestPad) (x : k.TestPad) : Prop :=
  ∀ b p A, (U.row p A).Strong (fun i => (xs i).pt b p A) (x.pt b p A)

lemma exists_pad (t : S.tests.Tag) (xs : ∀ i, (ks i).TestPad)
    (ht : ∀ i, S.tests.fit (ks i) t (xs i)) :
    ∃ x, U.Pad xs x ∧ S.tests.fit k t x := by
  have hg (b p A) := Eventually.of_forall (f := u.toFilter) fun i => ht i b p A
  have tame (b p A) := Gauge.tame (hg b p A)
  choose pt h using fun b p A => ((U.row p A).rep_iff _).mpr (tame b p A).bounded
  exact ⟨⟨pt, fun b p A => (U.L.site p).centered (h b p A)
      (.of_forall fun i => (xs i).centered b p A)⟩,
    fun b p A => ⟨h b p A, tame b p A⟩,
    fun b p A => (U.L.site p).fits (h b p A) (hg b p A)⟩


lemma strong_mul (p) {A B} {xs x} (hx : (U.row p A).Strong xs x)
    {ys y} (hy : (U.row p B).Strong ys y) :
    (U.row p (A * B)).Strong (fun i => ((ks i).sys p).regMul (ks i).reg (xs i) (ys i))
      ((k.sys p).regMul k.reg x y) :=
  (U.L.site p).strong_act _ ((U.L.site p).strong_mul hx hy) _ _ (U.track.mulIso A B)

private lemma eq_ae {xs : I → ℝ} {x y} (hx : Tendsto xs u (𝓝 x))
    (hy : ∀ᶠ i in u, xs i = y) : x = y :=
  tendsto_nhds_unique hx (tendsto_const_nhds.congr' (hy.mono fun _ h => h.symm))

lemma see [JTheory.{0}] (q : Query S)
    {xs : ∀ i, ℕ → (ks i).TestPad} {x : ℕ → k.TestPad}
    (hx : ∀ n, U.Pad (fun i => xs i n) (x n)) {ys y} (hy : U.Pad ys y)
    (hq : ∀ᶠ i in u, (ks i).see q (xs i) (ys i)) :
    k.see q x y := by
  cases q with
  | seed p z hz _ => exact eq_ae ((hy ..).tendsto_dist (U.seed p hz)) hq
  | act p e i _ =>
    exact eq_ae ((hy ..).tendsto_dist
      ((U.L.site p).strong_act _ (hx i.1 i.2 p _) _ _ (U.track.iso_map e))) hq
  | J p A i r => exact eq_ae (U.L.tendsto_J p (hy false .gen A) (hx i.1 i.2 p A).rep) hq
  | height A _ => exact U.L.h_le (hy false .gen A).rep hq
  | split p A B i _ =>
    exact eq_ae ((hx i.1 i.2 p _).tendsto_dist
      (U.strong_mul p (hy false p A) (hy true p B))) hq
  | sun p A i =>
    exact ((hy false p A).rep.congr hq).unique (U.L.sun_rep p (hx i.1 i.2 .gen A).rep)
  | mul p A B i j =>
    exact ((hy false p _).rep.congr hq).unique
      (U.strong_mul p (hx i.1 i.2 p A) (hx j.1 j.2 p B)).rep

end UL

theorem compact [Row.LimitTheory.{0}] [HaveUltra.{0,0}] [DyadicKMAPI.{0}]
    [Rack.LimitAPI] [JTheory.{0}] (S : Stage C n) : S.tests.Compact where
  start := by
    obtain ⟨k⟩ := candidate_nonempty S
    exact ⟨⟨fun _ _ _ => default⟩, k, fun t => ⟨⟨fun _ _ _ => 0,
      fun _ p _ => (k.sys p).centered_zero _⟩, fun b p A => (t b p A).fits_zero⟩⟩
  covers k x := by
    change k.TestPad at x
    choose t h using fun b p A => (x.centered b p A).fits
    exact ⟨t,h⟩
  lim u hu ks _ t x hx := by
    have : (UFrame.mk u).CI := ⟨hu⟩
    obtain ⟨k, ⟨U⟩⟩ := exists_ul u ks
    choose y hy ht using fun a => U.exists_pad (t a) _ (fun i => hx i a)
    exact ⟨k, y, ht, fun q a b => U.see q (xs := fun i n => x i (a n))
      (fun n => hy (a n)) (hy b)⟩

end OAI.NumberTheory.Langlands.LMS.Stage.Candidate
