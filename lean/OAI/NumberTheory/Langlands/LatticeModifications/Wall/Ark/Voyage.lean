module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Sat
public import OAI.NumberTheory.Langlands.VClosed.VClosed
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.FiniteString

/-! From a sailing generic point to a finite curve-realization of the voyage. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space Set Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Special O} {A B : R.Alg}

variable (H : Hold Y) {K : Type} [Field K] [Algebra R.k K] [IsAlgClosed K]
  (V : CFF.Place R.k K)
local notation "K₀" => CommAlgCat.of R.k K

lemma vc : VClosed (Bay V) := .of_frac K

scoped instance seaPerfect : PerfectRing (Bay V) R.p := by
  have := charP_of_injective_algebraMap (algebraMap R.k (Bay V)).injective R.p
  exact (vc V).perfect R.p

variable [CharP K R.p]

/-- Selected moving generic point in a curve field such that we can always sail home.
Here `home` concerns a valuative representative if one exists;
later the backdrop supplies such representatives by properness. -/
structure Sail (x : RootPt Y A) (y : RootPt Y K₀) : Prop where
  hd : Algebra.trdeg R.k K = 1
  sel : Selected H y
  moves : Moves y
  home : ∀ z : RootPt Y (Bay V), Selected H z → Rel y (z.map (sea V)) →
    ∃ p : Bay V ⟶ A, Rel x (z.map p)

/-- Existence of an ark. -/
def ArkExists (x : RootPt Y A) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra R.k L) (_ : IsAlgClosed L) (_ : CharP L R.p),
  ∃ W : CFF.Place R.k L, ∃ y, Sail H W x y

/-- A bank where we can land a selected root. -/
def CanLand (bank : ∀ Z, (Z ⟶ Y.space) → Prop) : Prop :=
  ∀ (A : R.Alg) [PerfectRing A R.p], VClosed A →
    ∀ x : RootPt Y A, Selected H x → ∃ Z g, bank Z g ∧ PerfectQP Z ∧ x.pt ∈ range g.app

/-- Localized SpreadAPI hypothesis. -/
def Spreads (S : Shape R) : Prop :=
  ∀ (D : CFF.FunctionField R.k) (x : S.RatStrings D.Generic) (w : D.Places),
    ∃ T, w ∉ T ∧ ∃ b : Backdrop S D T, b.generic.strings = x

private lemma first (hd : Algebra.trdeg R.k K = 1) (hs : Spreads S)
    (y : RootPt Y K₀) (hy : Selected H y) :
    ∃ D, ∃ (a : Dry V D) (T : Finset D.Places), ∃ h : a.w ∉ T,
    ∃ (b : Backdrop S D T) (c : Badge S (D.Reg T)) (z : RootPt Y (Bay V)),
    c.score = b.main ∧ Selected H z ∧ z.badge = c.map (a.reg h) ∧ Rel y (z.map (sea V)) := by
  obtain ⟨U,hu,t⟩ := (str y.badge).spread
  obtain ⟨D,a,r⟩ := dry V hd U hu
  obtain ⟨s,e⟩ := t a.f.hom.toRingHom a.f.hom.injective r
  obtain ⟨T,h,b,hb⟩ := hs D s a.w
  let c : Badge S (D.Reg T) := b.main.badge
  have hc : c.score = b.main := Score.badge_score _
  refine ⟨D,a,T,h,b,c,?_⟩
  suffices ∃ z : RootPt Y (Bay V), Selected H z ∧ z.badge = c.map (a.reg h) ∧ Rel y (z.map (sea V)) by
    obtain ⟨z,hz⟩ := this; exact ⟨z,hc,hz⟩
  refine extend H (Bay V) K₀ _ y hy ?_
  change str y.badge = str ((c.map (a.reg h)).map (sea V))
  rw [← Badge.map_comp,a.reg_sea,Badge.map_comp,str_map,← e,← hb]
  unfold str
  rw [Badge.score_map,hc]
  rfl

variable {x : RootPt Y A}

private lemma repair [PerfectRing A R.p] [PerfectRing B R.p]
    (i : A ⟶ B) (hi : Function.Injective i)
    (z : RootPt Y B) (hz : Selected H z)
    (b : Badge S A) (p : Y.space A)
    (hb : z.badge = b.map i) (hp : Y.space.map i p = z.pt)
    (e : Y.map.app p = H.pick b) :
    ∃ u : RootPt Y A, Selected H u ∧ u.map i = z ∧ u.badge = b ∧ u.pt = p := by
  obtain ⟨u,hu,bu,pu⟩ := select H b p e.symm (by
    have d : DenseRange (primeMap i) := by
      unfold primeMap
      rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
        (RingHom.injective_iff_ker_eq_bot i.hom.toRingHom).mp hi]
      exact bot_le
    exact fun q => closure_minimal (t := (point p) ⁻¹' H.s.set)
      (by rintro _ ⟨r,rfl⟩; rw [mem_preimage,← point_map,hp]; exact hz.mem r)
      (H.s.closed.preimage (continuous_point _)) (d q))
  refine ⟨u,hu,RootPt.ext ?_ ?_,bu,pu⟩
  · change u.badge.map i = _; rw [bu,hb]
  · change Y.space.map i u.pt = _; rw [pu,hp]

lemma voyage (hs : Spreads S) {bank : ∀ Z, (Z ⟶ Y.space) → Prop}
    (can : CanLand H bank) (hex : ArkExists H x) :
    ∃ D T, ∃ b : BG Y D T,
      T.Nonempty ∧ Selected H b.gen ∧ H.d ∈ b.event H.r ∧ Moves b.gen ∧
      (∃ w ∉ T, ∃ p : D.Loc w ⟶ A, Rel x ((b.sat w).map p)) ∧
      ∃ Z g, bank Z g ∧ b.main.pt ∈ range g.app := by
  obtain ⟨K,_,_,_,_,V,y,hy⟩ := hex
  -- Unload on a meromorphic backdrop.
  obtain ⟨D,a,T,h,b,t,z,ht,hz,bz,rel⟩ := first H V hy.hd hs y hy.sel
  -- Enlarge to spread out the point as well, via a bank chart.
  obtain ⟨Z,m,bm,pq,s,es⟩ := can _ (vc V) z hz
  obtain ⟨E,d,U,i,g,f,r,ne,sq,sg,sr,eq⟩ := bridge a h R.p hy.hd H.layer pq (m ≫ Y.map)
    (H.pick t) s (by
      rw [H.pick_map,← bz,hz.ok,← es]
      rfl)
  rw [Space.comp_app,H.pick_map] at eq
  obtain ⟨u,hu,uz,bu,pu⟩ := repair H (d.reg i) (d.reg_inj _) z hz (t.map g)
    (m.app r) (bz.trans ((congrArg (t.map ·) sg.symm).trans
      (Badge.map_comp ..))) (by rw [← m.naturality,sr,es]) eq
  -- Complete to a background.
  obtain ⟨c,mc,ev⟩ := sat H b f u hu (by
    rw [RootPt.score,bu,Badge.score_map,ht]
    change smap _ (smap g _) = _
    rw [← smap_comp,sq,smap_comp]; rfl)
  subst u
  refine ⟨E,U,c,ne,hu.map _,ev,?_,?_,Z,m,bm,r,pu.symm⟩
  · apply Moves.descend (f := d.f)
    apply hy.moves.rel
    rwa [BG.gen,← RootPt.map_comp,← d.reg_sea i,RootPt.map_comp,uz]
  · obtain ⟨p,hp⟩ := hy.home z hz rel
    refine ⟨d.w,i,d.loc ≫ p,?_⟩
    rw [← c.off _ i,RootPt.map_comp,← RootPt.map_comp _ _ d.loc]
    exact (show Rel x ((c.main.map (d.reg i)).map p) by rw [uz]; exact hp)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
