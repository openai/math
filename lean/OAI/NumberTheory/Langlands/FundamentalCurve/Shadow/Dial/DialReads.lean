module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial.DialProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArrowWatch
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Depth readings and arithmetic maps
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial

open ArithmeticIntersections Arith

variable {R S : Arith}

structure Reads (r : ℝ → R.C → ℝ) (A B : R.Bundle) (f : Mor A.gen B.gen)
    (q : ℝ → ℝ) (d : EReal) : Prop where
  rank (t) : q t = A.obsRank B (r t) f
  prof : Profile (fun t => A.obsDefect B (r t) f) q d

variable {r : ℝ → R.C → ℝ} {s : ℝ → S.C → ℝ}
variable {A B : R.Bundle} {f : Mor A.gen B.gen}
variable {q : ℝ → ℝ} {d : EReal}

theorem Reads.unique (h : Reads r A B f q d) {q' d'} (h' : Reads r A B f q' d') :
    q = q' ∧ d = d' := by
  obtain rfl : q = q' := funext fun t => (h.rank t).trans (h'.rank t).symm
  exact ⟨rfl,h.prof.unique h'.prof⟩

theorem Reads.strict (h : Reads r A B f q d) (hf : A.Rat B f) :
    A.StrictAt B (r 0) f ↔ 0 ≤ d :=
  h.prof.nonneg.trans (show _ ↔ A.StrictAt B (r 0) f from
    ⟨fun k => ⟨hf,k⟩,fun k => k.eq⟩) |>.symm

def tracks (r : ℝ → R.C → ℝ) (A B : R.Bundle) (f : Mor A.gen B.gen)
    (s : ℝ → S.C → ℝ) (C D : S.Bundle) (g : Mor C.gen D.gen) (x : ℝ) : Prop :=
  ∀ t, C.obsDefect D (s (x*t)) g = A.obsDefect B (r t) f ∧
    C.obsRank D (s (x*t)) g = A.obsRank B (r t) f

variable {C D : S.Bundle} {g : Mor C.gen D.gen}

theorem tracks.reads (m : tracks r A B f s C D g 1) (h : Reads s C D g q d) :
    Reads r A B f q d := by
  unfold tracks at m
  simp only [one_mul] at m
  refine ⟨fun t => (h.rank t).trans (m t).2, ?_⟩
  rw [← funext (fun t => (m t).1)]
  exact h.prof

theorem tracks.scale {x} (m : tracks r A B f s C D g x) (hx : 0 < x)
    {q' d'} (h : Reads r A B f q d) (h' : Reads s C D g q' d') :
    (∀ t, q' (x*t) = q t) ∧ d' = ↑x * d := by
  have a (t) : q' (x*t) = q t := by rw [h'.rank,(m t).2,h.rank]
  exact ⟨a,h.prof.scales h'.prof hx one_ne_zero
    (fun t => by rw [(m t).1,mul_one]) (fun t => by rw [a,mul_one])⟩

def coherent (s : ℝ → S.C → ℝ) : Prop :=
  ∀ t {X Y : S.C}, IsoA X Y → s t X = s t Y

theorem tracks_based {U : Ac} {F : AF U R.B} {G : AF U S.B}
    (m : BasedAddMap F G) {x : ℝ} (hs : coherent s) (hm : ∀ t X, s (x*t) (m.c X) = r t X)
    {X Y f} (hf : (F.bundle X).Rat (F.bundle Y) f) :
    tracks r (F.bundle X) (F.bundle Y) f s (G.bundle X) (G.bundle Y) (m.arrow f) x :=
  fun _ => m.obs_arrow f hf _ _ (hs _) (hm _)

theorem tracks_map (m : AddMap R S) {x : ℝ} (hs : coherent s)
    (hm : ∀ t X, s (x*t) (m.c X) = r t X)
    (hf : A.Rat B f) :
    tracks r A B f s (m.bundle A) (m.bundle B) (m.g.map f) x := by
  intro t
  have h {X} (p : Sb X) : s (x*t) (m.c.sub p).quot = r t p.quot := by
    rw [← hm]
    apply hs
    refine (m.c.sub p).proj_epic.iso (m.exactC.map_epic p.proj_epic) ?_
    rw [Sb.ker_proj,← m.exactC.sub_ker,Sb.ker_proj]
  constructor
  · rw [Bundle.obsDefect,m.domain hf,h]; rfl
  · rw [Bundle.obsRank,m.im hf,h,Bundle.obsRank,← hm t B.obj]; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Dial
