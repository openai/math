module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Voyage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Reef
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Float
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Source
import OAI.NumberTheory.Langlands.AG.ChartedDimension

/-! Cargo transfer. Application: ark for an already moving root. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open _root_.CategoryTheory AG Space Set Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Special O} {A B : R.Alg}

structure Tide (H : Hold Y) : Prop where
  prism : Prism R.toGround
  dye : Dye S
  compact {A : R.Alg} [PerfectRing A R.p] : VClosed A →
    ∀ p : Y.space A, (∀ q, point p q ∈ H.s.set) →
      ∀ z, (S.forget le_top).app z = Y.base.app p → ∃ b : Badge S A, b.data = z
  weld {A : R.Alg} {K : Type} [Field K] [Algebra R.k K] : VClosed A →
    ∀ i : A ⟶ CommAlgCat.of R.k K, IsLocalHom i.hom →
      ∀ x y : O.sp A, O.spBase.app x = O.spBase.app y →
        O.sp.map i x = O.sp.map i y → x = y
  cover {A : R.Alg} : VClosed A → ∀ p : Y.space A,
    ∃ Z, ∃ m : Z ⟶ Y.space, PQPChart m ∧ p ∈ range m.app

namespace Tide

variable {H : Hold Y} (t : Tide H) {K : Type} [Field K] [Algebra R.k K]
  [IsAlgClosed K] [CharP K R.p]

local notation "F" => CommAlgCat.of R.k K

include t

lemma cargo [PerfectRing A R.p] (v : VClosed A)
    (i : A ⟶ F) (hi : IsLocalHom i.hom) {x : RootPt Y F} (hx : Selected H x)
    (p : Y.space A) (hh : ∀ q, point p q ∈ H.s.set)
    (z : S.atlas ⊤ A)
    (hz : (S.forget le_top).app z = Y.base.app p)
    (ep : Y.space.map i p = x.pt) (ez : (S.atlas ⊤).map i z = x.badge.data) :
    ∃ y : RootPt Y A, Selected H y ∧ y.map i = x ∧ y.pt = p ∧ y.badge.data = z := by
  obtain ⟨b,hb⟩ := t.compact v p hh z hz
  obtain ⟨j,hj⟩ := t.dye K (b.map i) x.badge (by
    change (S.atlas ⊤).map i b.data = _
    rwa [hb])
  rw [← Badge.map_smul] at hj
  let y : RootPt Y A := ⟨j • b,p,(congrArg (S.forget le_top).app hb).trans hz⟩
  refine ⟨y,⟨?_,hh⟩,RootPt.ext hj ep,rfl,hb⟩
  change H.pick (j • b) = Y.map.app p
  exact t.weld v i hi _ _ ((H.r.base _ _).trans y.low)
    (by rw [H.pick_map,hj,← Y.map.naturality,ep,hx.ok])

variable [NeZero O.level]

/-- Descend root with point when the high lift is determined by a pad. -/
private lemma dip {L : Type} [Field L] [Algebra R.k L] [IsAlgClosed L] [CharP L R.p]
    {x : RootPt Y F} (hx : Selected H x)
    (σ : S.atlas O.level ⟶ S.atlas ⊤) (pad : σ.app (x.badge.low O.level) = x.badge.data)
    (i : CommAlgCat.of R.k L ⟶ F) {p} (ep : Y.space.map i p = x.pt) :
    ∃ y : RootPt Y (CommAlgCat.of R.k L), Selected H y ∧ y.map i = x := by
  let z := σ.app (Y.base.app p)
  have sq := (Y.base.naturality i p).symm.trans ((congrArg Y.base.app ep).trans x.low.symm)
  have eq : (S.atlas ⊤).map i z = x.badge.data := by
    rw [← σ.naturality,sq,pad]
  have hz : (S.forget (le_top : (O.level:ℕ∞) ≤ ⊤)).app z = Y.base.app p := by
    apply atlas_inj i i.hom.injective
    rw [← (S.forget _).naturality,sq,eq]
    rfl
  obtain ⟨y,hy,e,-⟩ := t.cargo (.field L) i (by infer_instance) hx p
    (fun q => by rw [Subsingleton.elim q (primeMap i ⊥),← point_map,ep]; exact hx.mem _)
    z hz ep eq
  exact ⟨y,hy,e⟩


/-- Already in position to be shipped on a voyage. -/
def Ready (x : RootPt Y F) : Prop :=
  ∃ y, Rel x y ∧ Moves y ∧ dimCl (point y.pt ⊥) ≤ 1 ∧
    ∃ σ : S.atlas O.level ⟶ S.atlas ⊤, σ.app (y.badge.low O.level) = y.badge.data

variable [ChartDimAPI R.k]

private lemma exportField {x : RootPt Y F} (hx : Selected H x) (ready : Ready x) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra R.k L) (_ : IsAlgClosed L) (_ : CharP L R.p),
      Algebra.trdeg R.k L = 1 ∧
      ∃ (i : CommAlgCat.of R.k L ⟶ F) (z : RootPt Y (CommAlgCat.of R.k L)),
        Selected H z ∧ Moves z ∧ Rel x (z.map i) := by
  obtain ⟨y,r,hm,small,σ,pad⟩ := ready
  have hy := hx.rel r
  obtain ⟨Z,m,pq,p,ep⟩ := t.cover (.field K) y.pt
  have lfe := pq.domain.locallyFiniteExpansion
  obtain ⟨L,_,_,_,dl,s,es⟩ := source lfe (point p ⊥)
  obtain ⟨i,hi⟩ := sourceLift lfe s es dl p rfl
  have := charP_of_injective_algebraMap (algebraMap R.k L).injective R.p
  obtain ⟨z,hz,e⟩ := t.dip hy σ pad i (p := m.app s) (by rw [← m.naturality,hi,ep])
  have mz := Moves.descend (show Moves (z.map i) by rw [e]; exact hm)
  refine ⟨L,_,_,inferInstance,inferInstance,?_,i,z,hz,mz,by rw [e]; exact r⟩
  have sma : (Algebra.trdeg R.k L).toENat ≤ 1 := by
    rw [dl,← pq.domain.charted.dimCl_etale H.stage pq.etale,ptMap_point,ep]
    exact small
  rcases Cardinal.le_one_iff.mp (Cardinal.toENat_le_one.mp sma) with a|a
  · have : Algebra.IsAlgebraic R.k L := trdeg_eq_zero_iff.mp a
    let j : CommAlgCat.of R.k L ⟶ baseAlg R.k := CommAlgCat.ofHom IsAlgClosed.lift
    refine (hz.moves mz (f := j) j.hom.injective ⟨z.map j,?_⟩).elim
    rw [← RootPt.map_comp,fromBase_baseAlg,Category.comp_id]; exact Rel.refl _
  · exact a

lemma moving_ready [PerfectRing A R.p] (v : VClosed A) [IsDomain A]
    {x : RootPt Y A} (hx : Selected H x) (h : Ready (x.map (toFrac A))) :
    ArkExists H x := by
  have := v.valuation
  have := v.algClosed
  have := charP_of_injective_algebraMap (algebraMap R.k (FractionRing A)).injective R.p
  have inj : Function.Injective (toFrac A) := IsFractionRing.injective A (FractionRing A)
  obtain ⟨L,_,_,_,_,dim,i,y,sy,my,rel⟩ :=
    t.exportField (hx.map (toFrac A)) h
  obtain ⟨V,f,hf⟩ := ocean (A := A) dim i.hom
  refine ⟨L,_,_,_,_,V,y,dim,sy,my,?_⟩
  intro z sz hz
  let p : Bay V ⟶ A := CommAlgCat.ofHom f
  have e : p ≫ toFrac A = sea V ≫ i := by ext u : 2; exact hf u
  exact ⟨p, hx.reflect (sz.map p) inj (by
    rw [← RootPt.map_comp,e,RootPt.map_comp]
    exact rel.trans (hz.map i))⟩


variable [WingIsolation R] [Clearance R.toGround]
  [MeadowQP R.toGround] [RoomLaw R] [OrbitLaw S]

lemma moving [PerfectRing A R.p] (v : VClosed A)
    {x : RootPt Y A} (hx : Selected H x) (hm : Moves x)
    (hd : DimLE H.s.space (S.overhead O.level + 1)) :
    ArkExists H x := by
  have := v.domain
  have := v.valuation
  have := v.algClosed
  have := charP_of_injective_algebraMap (algebraMap R.k (FractionRing A)).injective R.p
  have inj : Function.Injective (toFrac A) := IsFractionRing.injective A (FractionRing A)
  apply t.moving_ready v hx
  obtain ⟨y,r,C,h⟩ := normalize t.prism (x.map (toFrac A))
  have hy := (hx.map (toFrac A)).rel r
  refine ⟨y,r,(hx.moves hm inj).rel r,?_,_,h.full O.level⟩
  refine h.limit H.stage Y.equivariant_base H.s.stable ?_ _ (hy.mem _) (by rw [ptMap_point,y.low])
  have sc : Charted H.s.space := H.stage.red H.s.closed.isLocallyClosed
  intro u hu
  have a := image_bound H.stage sc H.s.inc (m := Fintype.card (S.Wing O.level) + 1)
    (by rwa [Nat.cast_add,Nat.cast_one,← S.overhead_eq]) u (by rwa [H.s.range])
  rwa [Nat.cast_add,Nat.cast_one] at a

end Tide
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
