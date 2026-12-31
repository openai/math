module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Locus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Principal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Audience

/-!
# Wide evaluations

At a closed test, we consider evaluations on atlas tiles which see deletion
denominators and measure trusted masks continuously, even on principal opens.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile}

open Forms Sites

/-- Continuity (absolute continuity of the tile mass on events). -/
def Tracks (f : B ⟶ A.F s) (m : Mask B) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ z, mass z ≤ δ →
    P.mass (A.locus (f (m z))) ≤ ε

/-- A wide evaluation. -/
structure Wide (d : Deco B) (f : B ⟶ A.F s) : Prop where
  closed : FppfClosed B
  units : ∀ b ∈ d.denom, IsUnit (f b)
  tracks' {C : CommAlgCat.{0} k} {i : B ⟶ C} {x} (hi : IsPrincipal i.op x)
      {t} (h : t ≤ s) (g : C ⟶ A.F t) (sq : i ≫ g = f ≫ A.res h) {m} :
      d.trust i m → Tracks g m

variable {d : Deco B} {f : B ⟶ A.F s}

lemma Tracks.of_map {i : B ⟶ C} {g : C ⟶ A.F s}
    (e : i ≫ g = f) {m : Mask B} (h : Tracks g (m.map i.hom.toRingHom)) :
    Tracks f m := e ▸ h

namespace Wide

variable (hf : Wide d f)
include hf

lemma tracks {m} (hm : d.Trusted m) : Tracks f m :=
  hf.tracks' (i := 𝟙 B) (principal_id_one _) le_rfl f (by rw [A.id]; rfl) hm

lemma res (h : t ≤ s) : Wide d (f ≫ A.res h) where
  closed := hf.closed
  units b hb := (hf.units b hb).map (A.res h).hom

  tracks' hi _ h' g sq := hf.tracks' hi (h'.trans h) g (by rwa [← A.comp h,← Category.assoc])

lemma openWide {i : B ⟶ C} {x} (hi : IsPrincipal i.op x)
    {g : C ⟶ A.F s} (sq : i ≫ g = f) :
    Wide (d.push i) g where
  closed := hi.fppfClosed hf.closed
  units := by
    rintro c ⟨b,hb,hc⟩
    apply isUnit_of_dvd_unit (map_dvd g.hom hc)
    show IsUnit ((i ≫ g) b)
    rw [sq]; exact hf.units b hb
  tracks' {D j y} hj _ h l e := by
    obtain ⟨_,pk⟩ := hj.comp_exists hi
    exact hf.tracks' (i := i ≫ j) pk h l (by rw [Category.assoc,e,← Category.assoc,sq])

lemma away {x} {g : Sites.away B x ⟶ A.F s} (sq : toAway B x ≫ g = f) :
    Wide (d.push (toAway B x)) g := hf.openWide (principal_toAway B x) sq

lemma pre {c : Deco C} {φ : C ⟶ B} (hφ : c.Hom d φ) (hc : FppfClosed C) :
    Wide c (φ ≫ f) where
  closed := hc
  units _ hb := hf.units _ (hφ.denom hb)
  tracks' {D i x} hi {t} h g sq m hm := by
    let j := toAway B (φ x)
    obtain ⟨p,e⟩ := hi.exists_lift (φ ≫ j) (toAway_unit _ _)
    have hu : IsUnit ((f ≫ A.res h) (φ x)) := by
      change IsUnit (((φ ≫ f) ≫ A.res h) x)
      rw [← sq]
      exact hi.map_unit.map g.hom

    obtain ⟨l,el⟩ := (principal_toAway B _).exists_lift _ hu
    have ep : p ≫ l = g := by
      have := hi.epi
      rw [← cancel_epi i, ← Category.assoc, e,Category.assoc,el,sq,Category.assoc]
    refine Tracks.of_map ep (hf.tracks' (principal_toAway B _) h l el ?_)
    apply hφ.trust
    rw [← e]
    exact c.trust_map i p m hm

/-- Extension to deletion. -/
def mer : d.Mer ⟶ A.F s :=
  d.merLift f hf.units

lemma mer_mer : d.mer ≫ hf.mer = f := d.mer_merLift ..

lemma res_mer (h : t ≤ s) : hf.mer ≫ A.res h = (hf.res h).mer := by
  rw [← cancel_epi d.mer, ← Category.assoc,mer_mer,mer_mer]

lemma map_mer {c : Deco C} {i : B ⟶ C} (hi : d.Hom c i) {g : C ⟶ A.F s}
    (hg : Wide c g) (sq : i ≫ g = f) : hi.merMap ≫ hg.mer = hf.mer := by
  rw [← cancel_epi d.mer,← Category.assoc,hi.mer_merMap,Category.assoc,mer_mer,mer_mer,sq]

end Wide

lemma wide_of_sees (hc : FppfClosed B) (hu : ∀ b ∈ d.denom, IsUnit (f b))
    (hs : d.Sees (fun b => P.mass (A.locus (f b)))) : Wide d f where
  closed := hc
  units := hu
  tracks' {C i x} hi {t} h g sq m hm := by
    have ux : IsUnit ((f ≫ A.res h) x) := sq ▸ hi.map_unit.map g.hom
    obtain ⟨j,ej⟩ := hi.exists_lift _ (toAway_unit B x)
    obtain ⟨l,el⟩ := (principal_toAway B x).exists_lift _ ux
    have e : j ≫ l = g := by
      have := hi.epi
      rw [← cancel_epi i,← Category.assoc,ej,el,sq]
    apply Tracks.of_map e
    intro ε hε
    obtain ⟨δ,hδ,bd⟩ := hs x _ (ej ▸ d.trust_map i j m hm) ε hε
    refine ⟨δ,hδ,fun z hz => ?_⟩
    obtain ⟨a,n,eqn,b⟩ := bd z hz
    have eq := congrArg l eqn
    rw [map_mul,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,el,map_pow] at eq
    apply (P.mono ?_).trans b
    refine (A.locus_dvd ?_).trans ((A.locus_res h (f a)).le.trans inf_le_right)
    change (f ≫ A.res h) a ∣ _
    rw [← eq]
    exact (ux.pow n).mul_right_dvd.mpr (dvd_refl _)

lemma Wide.tile_locally (hf : Wide d f)
    {L : ∀ ⦃Y⦄, (Y ⟶ d.test) → Prop} (hL : Locally d.test L)
    (Q : ∀ t, t ≤ s → Prop)
    (bot : Q ⊥ bot_le)
    (glue : ∀ t l r (h : t ≤ s) (d : Split t l r),
      Q l (d.left.trans h) → Q r (d.right.trans h) → Q t h)
    (loc : ∀ t (h : t ≤ s) (a : B) (g : Sites.away B a ⟶ A.F t)
      (_ : Wide (d.push (toAway B a)) g), toAway B a ≫ g = f ≫ A.res h →
      L (d.hom_push (toAway B a)).arrow → Q t h) :
    Q s le_rfl := by
  obtain ⟨z,hz,hl⟩ := hL.principal_finset hf.closed
  apply A.tile_cover Q bot glue f hz
  intro a ha t h hu
  obtain ⟨g,sq⟩ := (principal_toAway B a).exists_lift _ hu
  exact loc t h a g ((hf.res h).away sq) sq (Locally.holds (hl a ha _ (toAway_unit _ _)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
