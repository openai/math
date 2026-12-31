module

import OAI.NumberTheory.Langlands.Profile.InteractionLemmas
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip.Blast
public import OAI.NumberTheory.Langlands.FundamentalCurve.MillAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip.Draft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip.Flow

/-!
# Peak/Pit criteria via a tape bobbin.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level} {X : B.R.N}
variable [SecondCountableTopology T.K]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r}

@[expose] public section

def windowClaim (hl : lie q ≤ L) (f g : Profile q.G) : Wires.Claim L.ground :=
  L.ground.D ((Pattern.crossing f g).pull (projOfLE hl))

structure Bobbin (L : T.Level) (l : t.Label q.G) (w : ℝ) (X : B.R.N) : Prop where
  level : lie q ≤ L
  works : (lie q).IsTape l
  unit : t.mult = 1
  nonneg : 0 ≤ w
  neutral : (t.T w).Neutral
  eqn : X = neutral.inN

namespace Bobbin

variable {l : t.Label q.G} {w : ℝ} (b : Bobbin L l w X)

def cut (f : Profile q.G) : (B.R.ofN X).Cut := b.eqn.symm ▸ l.kernel w f

structure Inscribes (f : Profile q.G) (A : L.Funnel X) : Prop where
  fits : f.mass ≤ w
  thick : A.Thick
  index : A.index = b.cut f

end Bobbin
end

namespace Bobbin

variable {l : t.Label q.G} {w : ℝ} {b : Bobbin L l w X}
variable {A C : L.Funnel X} {f g : Profile q.G} {Z : B.R.N}
variable [L.BenchKit] [L.MillLaws]
open scoped BenchKit

structure Emits {A C : L.Funnel X} (b : Bobbin L l w X) (f g : Profile q.G) {Z : B.R.N}
    (j : Cuff (C.pad Z).pit) (i : Cuff (A.pad Z).slot) : Prop where
  rank : L.wires.size j.tag = w - g.mass
  lower {F : Pattern (TimeGroup q.G)} : Contact.Erodes f F.toProfile g →
    L.ground.Tests L.wires.score.nu (F.pull (projOfLE b.level))
      (L.compareOp (L.liftArrow ((C.pad Z).rootIn j)) (L.liftArrow ((A.pad Z).pipe i)))
  upper {U : Pattern (TimeGroup q.G)} : Contact.Caps f g U.toProfile →
    f.mass + g.mass ≤ w → ∀ x y, (U.pull (projOfLE b.level)) (x/y) = 0 →
      L.wires.Capped (L.ground.D (U.pull (projOfLE b.level)) x y) (windowClaim b.level f g x y)
        (L.compareOp (L.liftArrow ((C.pad Z).rootIn j)) (L.liftArrow ((A.pad Z).pipe i)) x y)
  denom {U : Pattern (TimeGroup q.G)} : Contact.Caps f g U.toProfile →
    U.IsProfile → w = f.mass + g.mass →
    L.denoms.Has (U.pull (projOfLE b.level))
      (L.compareOp (L.liftArrow ((C.pad Z).rootIn j)) (L.liftArrow ((A.pad Z).pipe i)))

lemma emit (ha : b.Inscribes f A) (hc : b.Inscribes g C) (ce : C.Epic)
    (hz : (L.wire Z).rank = 1) (j : Cuff (C.pad Z).pit) (i : Cuff (A.pad Z).slot) :
    Emits (A := A) (C := C) b f g j i := by
  rcases b with ⟨hl,tape,mult,w0,n,rfl⟩
  let m : Mill q := ⟨r,t,l,tape,w,w0,n,Z⟩
  have p : m.Provides L f g
      (L.liftArrow ((C.pad Z).rootIn j)) (L.liftArrow ((A.pad Z).pipe i)) := by
    refine ⟨hl,⟨hc.fits,Lip.rootIn_firm j (ce.pad Z),?_⟩,
      ha.fits,Lip.pipe_firm i (ha.thick.pad hz),?_⟩
    · erw [Lip.rootIn_image,Lip.index_pad,hc.index]; rfl
    · erw [Lip.pipe_ker,Lip.index_pad,ha.index]; rfl

  have z : (B.R.ofN Z).rank = 1 := by
    refine Eq.trans ?_ ((Spool.hard L Z).size_tag.trans hz)
    exact ((len _).rk_aid (B.R.ofN Z).gen).symm
  have em : m.mult = 1 := by
    change t.mult * (B.R.ofN Z).rank = 1
    rw [z,mult,mul_one]
  have e : windowClaim hl f g = p.bill := by
    funext x y χ
    rw [Mill.Provides.bill,em,ENNReal.ofReal_one,one_mul]
    rfl
  refine ⟨p.outcome.source.trans (by rw [em,one_mul]),p.outcome.lower,?_,
    fun h k e => p.outcome.denom e h k⟩
  intro U hu hw x y hz
  rw [e]
  exact p.outcome.upper hw hu x y hz

public lemma high [L.Coffers] (ha : b.Inscribes f A) (hc : b.Inscribes g C)
    (ce : C.Epic) {F : Pattern (TimeGroup q.G)} (er : Contact.Erodes f F.toProfile g)
    {U : Pattern (TimeGroup q.G)} (cp : Contact.Caps f g U.toProfile)
    (hw : f.mass + g.mass ≤ w)
    {S c} (cr : ∀ z, z ∉ S → L.transverse.Credit (C.puff A z) (c z)) :
    C.High A (F.pull (projOfLE b.level)) (U.pull (projOfLE b.level))
      (windowClaim b.level f g) S c := by
  rintro Z hz i ⟨j⟩ _ hs
  have d := emit ha hc ce hz j i
  exact Lip.peak _ _ j i hs (d.lower er) (d.upper cp hw)
    (fun z h => Lip.credit_pad _ _ _ hz z _ (cr z h))

public lemma low {A' : L.Funnel X}
    (ha : b.Inscribes f A') (hc : b.Inscribes g C) (ce : C.Epic) (he : A.Has A')
    {U : Pattern (TimeGroup q.G)} (hu : U.IsProfile)
    (cp : Contact.Caps f g U.toProfile) (e : w = f.mass + g.mass)
    {f' : Profile q.G} (hf : f ≤ f') {r} (hr : r < f.mass) :
    C.Low A (U.pull (projOfLE b.level)) (windowClaim b.level f' g) r := by
  refine ⟨A'.slot,?_⟩
  rintro Z hz i ⟨j⟩ ⟨i'⟩
  have d := emit ha hc ce hz j i'
  refine Lip.pit_of _ _ j i (he.pad Z) i' (d.denom cp hu e) ?_
    (by rw [d.rank]; linarith)
  intro x y hu χ t ht
  exact ((d.upper cp e.ge x y hu).bound χ t ht).trans
    (Ground.D_mono (fun _ => Profile.interaction_mono hf le_rfl _) x y χ)

end Bobbin
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
