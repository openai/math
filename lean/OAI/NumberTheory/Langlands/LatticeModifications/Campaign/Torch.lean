module

public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Kindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Updraft
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Beam
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Skyfall.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Skyfall.Coast.Pyre
import OAI.AlgebraicGeometry.Langlands.Berk.Connected

/-!
# Long activation

The low anchor supplied by Updraft leaves an intercept gap. A
constant sticker high enough against the local sting gives a
shot, so a dispatch to a bill where `beam` controls growth; the
price there contradicts that gap.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign

open AlgebraicGeometry.Langlands
open Wall Scene Sampling Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges} {P : Reserve}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)}

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

lemma fixed_regular (C : Scene Q l.field) (c K) :
    Sticker.Regular ((fun _ _ => K) : Sticker (l.setting B).plaques C.Strings) C.ball c where
  bounded := ⟨|K|,fun _ _ => le_rfl⟩
  natural _ _ _ := rfl
  printed _ := continuous_const
  plateau _ _ _ _ _ _ := rfl
  patterned _ _ _ _ ε he := Eventually.of_forall fun _ _ _ => by simpa using he.le

lemma curvePath {R : Roster} (F : FieldOver R.toGround) : CurvePath (R := R) F := by
  intro A _ _ _ _ _ _ h
  let := h.1
  let := Berk.connectedSpace F.K A
  infer_instance

lemma slope {b d R j : ℝ} (rp : 0 < R) (h : b < d) :
    ∃ g > 1 * j, g * R < d + 1 * j * R - b := by
  have := (lt_div_iff₀ rp).mpr (show 1*j*R < d+1*j*R-b by linarith)
  exact (exists_between this).imp fun g => And.imp_right (lt_div_iff₀ rp).mp

open AG

variable [U.CI] [MatchAPI] [TuningAPI] [RippleAPI.{u}]
    {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
    {E : Surface (U.Sky (r.poses a)) A} {vp : Viewport U}

public theorem Audible.uncapped
    (aud : Audible r U a (r.votes a P) vp.width E)
    (tre : Treasurer r a vp E)
    (api : BallChordAPI) (wind : l.Upwind)
    (hw : Tendsto vp.width U.f atTop) :
    r.Uncapped U a P vp E where
  toTreasurer := tre
  width := hw
  vital {B} _ _ {Q C w hv L} sees mat unary := by
    refine ⟨tre,hw,sees,⟨?_⟩⟩
    intro T c₀ x D xp dp M act steady ball shots ε ep
    have trained : Trained r a U P w hv L := ⟨tre.valid,sees,mat,steady.harbor⟩
    obtain ⟨μ,mp,size,cm,_⟩ := dial_margin (lt_min xp ep) c₀ 0
    obtain ⟨mx,me⟩ := le_min_iff.mp size
    refine ⟨μ,mp,aud.tuned .deep ⟨D,fun _ _ => le_rfl⟩ ⟨0,fun _ _ => le_rfl⟩ _ _ _ _ _ _ _ ?_⟩
    intro ξ c d j N clear R dR I' V f hf H s _ pay v
    let ρ : V.Reindex U := ⟨f,hf⟩
    have := ρ.ci
    have t := trained.reindex hf
    have wh := hw.comp hf
    obtain ⟨n,repr⟩ := v.repr
    obtain ⟨b,_,lt,h,low⟩ := v.gap
    obtain ⟨z⟩ := s.coast t (Skyfall.thick_top wh) unary wind
      v.site (k := n) (Eventually.of_forall fun i => (repr i).1) low
    obtain ⟨K,big,trap,shot⟩ := shots (max 0 (z.K + 2))
    obtain ⟨kp,room⟩ := max_lt_iff.mp big
    obtain ⟨α,follows⟩ := z.following
    have sting := z.stings α kp room t steady (curvePath (R := l.roster B) l.field)
    have rp := (clear.c_pos.trans clear.lt).trans_le dR
    obtain ⟨i,_⟩ := low.exists
    have gap : b < D - μ := lt.trans_le ((h i).trans (sub_le_sub le_rfl me))
    obtain ⟨g,hg,rate⟩ := slope (j := j) rp gap
    obtain ⟨m,k,γ,walk,smoke⟩ := clear.dispatch.beam api ball follows sting steady
      (fixed_regular C c₀ K) (fixed_regular C c₀ 0) trap
      (shot.reduce zero_le_one (clear.ξ_le.trans mx) le_rfl)
      clear.c_pos (cm.trans clear.low) clear.lt one_pos le_rfl hg
    obtain ⟨q,hq⟩ := clear.sel m
    exact z.blocks wh t steady rp (clear.honest m) (hf.eventually act.ready)
      (pay m q hq (max_lt dp dp)) walk rate smoke

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
