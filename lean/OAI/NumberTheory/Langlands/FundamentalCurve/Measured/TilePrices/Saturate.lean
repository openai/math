module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Shield

/-!
# Support after saturation

On any principal neighborhood of a closed test, the values of the
saturated coefficient system are supported by the full test (not the
neighborhood). To show no residual globals, we compare representatives on
overlaps and eliminate denominators via addition (`Pocket.span`).
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile} (T : TilePrices A)

open Forms Sites HeckeLFunctions.Lift
variable {D : Display k} {W X Y Z : D.Test} {F : Deco.Family D}

local notation "β" f:max => Quiver.Hom.unop (baseMap f)

lemma wide_open (hF : F.Exact) {f : X.base.unop ⟶ A.F s} (hf : Wide (F.dec X) f)
    {i : Y ⟶ X} {a} (hi : IsPrincipal (baseMap i) a) {g : Y.base.unop ⟶ A.F s}
    (sq : β i ≫ g = f) : Wide (F.dec Y) g :=
  hF i ▸ hf.openWide hi sq

lemma cut_dread_res (i : Y ⟶ X)
    {f : X.base.unop ⟶ A.F s} (hf : Wide (F.dec X) f) (h : t ≤ s)
    {g : Y.base.unop ⟶ A.F t} (hg : Wide (F.dec Y) g) (sq : β i ≫ g = f ≫ A.res h) (x) :
    T.cut h (T.dread hf x) = T.dread hg (resm F.values i x) :=
  T.cut_dread hf h (F.hom i) hg sq x

variable (F)

/-- The ideal within the all-coefficients ideal testing that all readings over
principal neighborhoods have support over the full test. -/
def kernel : VSub F.values where
  on W :=
    { carrier := {x | x ∈ F.plus.on W ∧
        ∀ {X Y : D.Test} {a} {i : Y ⟶ X}, IsPrincipal (baseMap i) a → FppfClosed X.base.unop →
          ∀ {s} {g : Y.base.unop ⟶ A.F s} (hg : Wide (F.dec Y) g) (j : Y ⟶ W),
            T.Shield (β i ≫ g) (T.dread hg (resm F.values j x))}
      zero_mem' := ⟨(F.plus.on _).zero_mem,fun _ _ _ _ _ _ => by rw [map_zero,map_zero]; exact .zero⟩
      add_mem' hx hy := ⟨(F.plus.on _).add_mem hx.1 hy.1,fun hi hc _ _ hg j => by
        rw [map_add,map_add]; exact (hx.2 hi hc hg j).add (hy.2 hi hc hg j)⟩
      smul_mem' c _ hx := ⟨(F.plus.on _).smul_mem c hx.1,fun hi hc _ _ hg j => by
        obtain ⟨_,hn⟩ := exists_nat_gt |c|
        rw [map_smul]; exact (hx.2 hi hc hg j).scaled (T.dread_smul hg hn _)⟩ }
  res _ _ i _ hx := ⟨F.plus.res i hx.1,fun hi hc _ _ hg _ => by
    rw [← resm_comp_apply]
    exact hx.2 hi hc hg _⟩

variable {T F} {i : Y ⟶ X} {a : X.base.unop} {g : Y.base.unop ⟶ A.F s}

lemma kernel_here (hi : IsPrincipal (baseMap i) a) (hc : FppfClosed X.base.unop)
    (hg : Wide (F.dec Y) g) {y} (hy : y ∈ (T.kernel F).on Y) :
    T.Shield (β i ≫ g) (T.dread hg y) := by
  simpa only [resm_id,LinearMap.id_apply] using hy.2 hi hc hg (𝟙 Y)

lemma kernel_solid (T : TilePrices A) (F : Deco.Family D) : F.Solid (T.kernel F) := by
  intro X x y hx hh hy
  refine ⟨F.plus_solid hx hh.1 hy, ?_⟩
  intro _ _ _ _ hi hc _ _ hg j
  apply (hh.2 hi hc hg j).mono
  change |T.dread _ ((F.hom j).dmap _)| ≤ |T.dread _ ((F.hom j).dmap _)|
  rw [(F.hom j).dmap_dsym hx, (F.hom j).dmap_dsym (hx.mono hy)]
  exact T.dread_dom hg (hx.map _) ((F.hom j).dSeq_dom hy)

variable [IsSite D]

lemma open_exists (X : D.Test) (a) :
    ∃ (Y : D.Test) (i : Y ⟶ X), Cartesian i ∧ IsPrincipal (baseMap i) a := by
  obtain ⟨_,i,h,e⟩ := IsSite.hasLift X _ (principal_toAway _ a).flat
  exact ⟨_,i,h,by rw [e]; exact principal_toAway _ _⟩

variable (T) (hF : F.Exact)
include hF

lemma kernel_local : (T.kernel F).IsLocal := by
  intro W x hx
  refine ⟨F.plus_local _ _ (hx.mono (fun _ _ h => h.1)), ?_⟩
  intro X Y a i hi hc s g hg j
  obtain ⟨_,hw,hl⟩ := (hx.pull j).principal_finset hg.closed
  let y := T.dread hg (resm F.values j x)
  suffices T.Shield (β i ≫ g ≫ A.res le_rfl) (T.cut le_rfl y) by
    simpa only [A.id,Category.comp_id,cut_id] using this
  refine A.tile_cover (fun t h => T.Shield (β i ≫ g ≫ A.res h) (T.cut h y))
    ⟨0,(Subsingleton.elim ..).le⟩ ?_ g hw ?_
  · intro _ _ _ _ d hl hr
    exact Shield.glue d (by rwa [cut_cut,Category.assoc,Category.assoc,A.comp])
      (by rwa [cut_cut,Category.assoc,Category.assoc,A.comp])
  · intro b hb t h hu
    obtain ⟨Z,p,_,hp⟩ := open_exists Y b
    obtain ⟨_,hq⟩ := hp.comp_exists hi
    rw [← baseMap_comp] at hq
    obtain ⟨k,sq⟩ := IsPrincipal.exists_lift (f := β p) hp _ hu
    have hk := wide_open hF (hg.res h) hp sq
    have hz := Locally.holds (hl _ hb p (IsPrincipal.map_unit (f := β p) hp))
    have z := kernel_here hq hc hk hz
    rw [baseMap_comp,unop_comp,Category.assoc,sq,resm_comp_apply] at z
    unfold y
    rwa [T.cut_dread_res p hg h hk sq]

lemma kernel_circle : F.circle ≤ T.kernel F := by
  intro W x hx
  refine T.kernel_local hF _ _ ((F.pbVal.mem_close.mp hx).mono ?_)
  intro Z j hj
  refine ⟨F.plus.res j (F.circle_le W hx),?_⟩
  intro _ _ _ _ hi _ _ _ hg k
  exact T.bound_pb hg hi rfl (F.pbVal.res k hj)

variable {T}

lemma reps_shade (r : Reps (T.kernel F)) (hi : IsPrincipal (baseMap i) a)
    (hc : FppfClosed X.base.unop) (hg : Wide (F.dec Y) g) {y} (hy : r.has y)
    {b} {j : Z ⟶ X} (cj : Cartesian j) (hj : IsPrincipal (baseMap j) b)
    {z} (hz : r.has z) (hb : z ∈ F.allVal.on Z)
    {v} (e : (β i ≫ g) b * v = 1) :
    T.Shade (β i ≫ g) v (T.dread hg y) := by
  obtain ⟨_,p,_,hp⟩ := open_exists Y ((β i) b)
  obtain ⟨k,sq⟩ := IsPrincipal.exists_lift (f := β p) hp g (IsUnit.of_mul_eq_one _ e)
  have hk := wide_open hF hg hp sq
  obtain ⟨l,el⟩ := IsPrincipal.exists_lift (f := β j) hj (β i ≫ β p)
    (IsPrincipal.map_unit (f := β p) hp)
  obtain ⟨q,_,eq⟩ := cj.exists_lift (p ≫ i) l.op (by rw [baseMap_comp]; exact Quiver.Hom.unop_inj el.symm)
  have sq' : β j ≫ β q ≫ k = β i ≫ g := by rw [eq,Quiver.Hom.unop_op,← Category.assoc,el,Category.assoc,sq]
  have hk' := hk.pre (F.hom q) (hj.fppfClosed hc)
  apply (Shade.away hj sq' e (T.bound_self hk' hb)).adjust
  rw [T.map_dread hg (F.hom p) hk sq,T.map_dread hk' (F.hom q) hk rfl,← map_sub]
  obtain ⟨_,hu⟩ := hp.comp_exists hi
  rw [← baseMap_comp] at hu
  have hh := kernel_here hu hc hk (r.diff (r.res p hy) (r.res q hz))
  rw [baseMap_comp,unop_comp,Category.assoc,sq] at hh
  exact hh

variable (T)

lemma kernel_sat : F.Saturated (T.kernel F) where
  local_mem := T.kernel_local hF
  solid := T.kernel_solid F
  circle := T.kernel_circle hF
  plus _ _ h := h.1
  vanish r hr _ _ hx := by
    refine ⟨hr hx,?_⟩
    intro X Y a i hi hc s g hg j
    have hl : Locally X (fun Z _ => ∃ z, r.has z ∧ z ∈ F.allVal.on Z) :=
      (r.loc X).bind (fun _ _ ⟨_,hz⟩ =>
        (F.allVal.mem_close.mp (hr hz)).mono (fun _ f hf => ⟨_,r.res f hz,hf⟩))
    obtain ⟨_,hw,hl⟩ := hl.principal_finset hc
    refine Pocket.span hw (fun b hb c => ?_)
    obtain ⟨_,k,ck,hk⟩ := open_exists X (c*b)
    have ub := IsPrincipal.map_unit (f := β k) hk
    rw [map_mul] at ub
    obtain ⟨_,hz,hc'⟩ := Locally.holds (hl b hb k (isUnit_of_mul_isUnit_right ub))
    intro t h v e
    rw [Category.assoc] at e
    rw [cut_dread_self,Category.assoc]
    exact reps_shade hF r hi hc (hg.res h) (r.res j hx) ck hk hz hc' e

/-- Support after saturation. -/
lemma star_support (hi : IsPrincipal (baseMap i) a) (hc : FppfClosed X.base.unop)
    (hg : Wide (F.dec Y) g) {y} (hy : y ∈ F.star.on Y) :
    T.Shield (β i ≫ g) (T.dread hg y) :=
  kernel_here hi hc hg ((T.kernel_sat hF).least _ hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices
