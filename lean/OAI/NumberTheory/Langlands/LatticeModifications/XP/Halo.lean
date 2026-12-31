module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Boiler
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ascent
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Motion

/-!
# Widening a horizontal station

The shade lifts its torches (including literally low and fee-zero conventions,
and using exactly the same punch).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Script}

section

variable {x : Year K S} {p q : Lamp x.bench} (u : p.Shade q)

@[instance_reducible]
def Torch.wide (t : Torch x q) : Torch x p where
  cut m c k A :=
    if k then p.deep _
    else if c = 0 then ⊤
    else u.lift (t.cut m c k A)
  punch := t.punch

end

variable {T : Theme I} {x : Years K T} {p q : ∀ i, Lamp (x i).bench}

namespace Torches

variable (t : Torches x q) (u : ∀ i, (p i).Shade (q i))
variable {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

@[instance_reducible]
def wide : Torches x p := fun i => (t i).wide (u i)

lemma wide_flat : Flat (m.station U F) a ((t.wide u).duo F a m) where
  zone := rfl
  low c := by
    funext i A
    exact (Mor.push_top _).symm
  zero := by
    funext i A
    simp [wide,Torch.wide,duo,Duplex.hi]; rfl

lemma wide_agrees
    (g : Flat (m.station U F) a (t.duo F a m)) (s : ∀ᶠ i in U.f, (u i).Sound) :
    Shades.Agrees u (m.station U F) ((t.wide u).duo F a m) (t.duo F a m) := by
  refine ⟨s,rfl,?_⟩
  rintro c (_|_)
  · by_cases h : c = 0
    · subst c
      change Shades.Matches _ _ _ ((t.duo F a m).hi 0)
      rw [g.zero, show ((t.wide u).duo F a m).cut 0 false = ⊤ from
        (wide_flat (U := U) t u).zero]
      exact s.mono fun i si _ => si.matches_top _
    · exact Filter.Eventually.of_forall fun i A => by
        simp [wide,Torch.wide,duo,h]
        exact rfl
  · change Shades.Matches _ _ _ ((t.duo F a m).lo c)
    rw [g.low]
    filter_upwards [s] with i si A
    let X := ((x i).gear (m i)).v (deg A)
    change (u i).Matches _ (((q i).τ.app ((q i).eval X)).push ⊤)
    simpa [si.zero] using! si.matches_deep X

def Staged (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) :=
  ∀ w c, Live F a w c → ∀ y, F.White y → w ≤ y → ∀ k,
    Stage (m.station U F) w y ((t.duo F a m).cut c k) ((t.duo F a m).cut c k)

def RootFree (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) :=
  ∀ w c, Live F a w c → ∀ k,
    OrdFree (m.station U F) w ((t.duo F a m).cut c k)

variable {t u} [ShadeTools]

lemma LitUp.wide {d} (g : t.LitUp U F a m d)
    (st : t.Staged U F a m)
    (s : ∀ᶠ i in U.f, (u i).Sound) (hi : ∀ᶠ i in U.f, ∃ v, (p i).Inner v)
    (f : (t.wide u).RootFree U F a m) :
    (t.wide u).LitUp U F a m d := by
  have agr := wide_agrees t u g.pledge.flat s
  have reg : ((t.wide u).duo F a m).Regular (m.station U F) (head F a) :=
    agr.regular hi f ⟨g.pledge.rates,g.stretch,g.pledge.sales⟩ st
  refine ⟨g.pos,g.unary,⟨wide_flat t u,reg.toRates,reg.sales,?_,g.pledge.mints,?_⟩,reg.stretch⟩
  · intro w
    obtain ⟨r,hr,h⟩ := g.pledge.quotes w
    exact ⟨_,hr,fun _ l => (agr.quote_iff ..).mpr (h _ l)⟩
  · intro _ _ _ p l _ _ _ hr; exact (agr.walks_iff ..).mpr (g.pledge.pitch _ _ _ p l _ hr)

lemma Funds.wide {b s d} (g : t.Funds U F a m b s d) (st : t.Staged U F a m)
    (aw : Aboard (M := x.machine m) (m.station U F) p)
    (fl : unitFloor (M := x.machine m) (m.station U F) p)
    (ok : ∀ᶠ i in U.f, (u i).Sound)
    (hi : ∀ᶠ i in U.f, ∃ v, (p i).Inner v)
    (f : (t.wide u).RootFree U F a m) :
    (t.wide u).Funds U F a m b s d :=
  ⟨g.age,g.lit.wide st ok hi f,aw,fl,g.joined⟩

end Torches
end OAI.NumberTheory.Langlands.LatticeModifications.XP
