module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Parameters
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
import OAI.NumberTheory.Transcendence.Geo.Smooth.NilLift

/-!
# Parameters at nilpotent points

Identify the actual integral formal groups. The panel coordinates of
a point in the formal completion at zero are nilpotent. There is
a unique homomorphism out of the power series stage giving this point.
The test applies even over rings outside the category Jar.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar IsLocalRing

variable {S : Scheme.{0}} {X : AGp S} {a b : Jar S}
variable {R T : Type} [CommRing R] [CommRing T] {s : S.pt R} {t : S.pt T}
variable {ι : Type}

/-- Points reducing to zero at every field point. -/
def Dew (x : X.pt s) : Prop :=
  ∀ (K : Type) [Field K] (φ : R →+* K), X.map φ rfl x = 0

namespace Jar
open MvPowerSeries
variable [Finite ι]

lemma nil_eval (φ : T →+* R) (x : ι → R) (h : ∀ i, IsNilpotent (x i)) :
    ∃ f : MvPowerSeries ι T →+* R, f.comp C = φ ∧ ∀ i, f (MvPowerSeries.X i) = x i := by
  let : UniformSpace R := ⊥
  let : UniformSpace T := ⊥
  have hx : HasEval x := ⟨fun i => (h i).isTopologicallyNilpotent,by simp⟩
  have hc : Continuous φ := continuous_of_discreteTopology
  exact ⟨eval₂Hom hc hx,RingHom.ext (by simp [coe_eval₂Hom]),by simp [coe_eval₂Hom]⟩

lemma span_X (z : a.ps ι) :
    z - C (constantCoeff z) ∈ (Ideal.span (Set.range MvPowerSeries.X) : Ideal (a.ps ι)) := by
  by_cases h : (Ideal.span (Set.range MvPowerSeries.X) : Ideal (a.ps ι)) = ⊤
  · simp [h]
  obtain ⟨b,q,_,e⟩ := exists_quotient _ _ h
  have hx i : MvPowerSeries.X i ∈ RingHom.ker q.val :=
    e.symm ▸ Ideal.subset_span (Set.mem_range_self _)
  have eq : q.val = (q.val.comp C).comp constantCoeff :=
    ps_ring_ext _ _ (by simp)
      (fun i => (show q.val (MvPowerSeries.X i) = 0 from hx i).trans (by simp))
  rw [← e,RingHom.mem_ker,map_sub,sub_eq_zero]
  exact DFunLike.congr_fun eq z

lemma nil_ext (f g : (a.ps ι).R →+* R) (h : f.comp C = g.comp C)
    (hx : ∀ i, f (MvPowerSeries.X i) = g (MvPowerSeries.X i))
    (nil : ∀ i, IsNilpotent (g (MvPowerSeries.X i))) :
    f = g := by
  let := Fintype.ofFinite ι
  let I := Ideal.span (Set.range fun i => g (MvPowerSeries.X i))
  have le : I ≤ nilradical R :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr (fun i => mem_nilradical.mpr (nil i)))
  have fg : I.FG := Submodule.fg_span (Set.finite_range _)
  have e (n : ℕ) (z : a.ps ι) : f z - g z ∈ I ^ n := by
    induction n generalizing z with
    | zero => simp
    | succ n ih =>
      obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp (span_X z)
      have fc : f (C (constantCoeff z)) = g (C (constantCoeff z)) :=
        DFunLike.congr_fun h _
      rw [pow_succ, ← eq_sub_iff_add_eq.mp hc,map_add,map_add,fc,add_sub_add_right_eq_sub,
        map_sum,map_sum,← Finset.sum_sub_distrib]
      apply Submodule.sum_mem
      intro i _
      rw [map_mul,map_mul,hx,← sub_mul]
      exact Ideal.mul_mem_mul (ih _) (Ideal.subset_span (Set.mem_range_self _))
  obtain ⟨n,hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg le fg
  exact RingHom.ext fun z => sub_eq_zero.mp (hn (e n z))

end Jar

lemma dew_nil (x : R)
    (h : ∀ (K : Type) [Field K] (φ : R →+* K), φ x = 0) : IsNilpotent x := by
  rw [← mem_nilradical,nilradical,Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro I ⟨-,_⟩
  exact Ideal.algebraMap_residueField_eq_zero.mp (h _ _)

namespace Dew

variable {x y : X.pt s} {Y : AGp S}

lemma test {K : Type} [Field K] {v : S.pt K} (h : Dew x)
    (φ : R →+* K) (e : s.map φ = v) : X.map φ e x = 0 := by subst v; exact h _ _

lemma map (h : Dew x) (φ : R →+* T) (e : s.map φ = t) :
    Dew (X.map φ e x) :=
  fun _ _ _ => (map_map ..).trans (h.test _ _)

lemma zero : Dew (0 : X.pt s) := fun _ _ _ => map_zero _
lemma add (hx : Dew x) (hy : Dew y) : Dew (x+y) :=
  fun _ _ _ => by rw [map_add,hx.test,hy.test,zero_add]
lemma pair (hx : Dew x) {y : Y.pt s} (hy : Dew y) : Dew (pairPt x y) :=
  fun _ _ _ => by rw [map_pairPt,hx.test,hy.test]; simp

lemma app (hx : Dew x) (m : X ⟶ Y) : Dew (m.pt s x) := by
  intro K _ φ
  simpa using congrArg (m.pt _) (hx K φ)

lemma small {x : X.pt a.s} (h : Dew x) : x ∈ cap X a :=
  h (ResidueField a) a.tip.val

end Dew

namespace Panel
variable (P : Panel a X ι)

open MvPowerSeries AffineSpace

def lengthCoord (u v : P.U.pt R) (i : ι) :=
  ptCoord (P.e.pt u) i - ptCoord (P.e.pt v) i

lemma length_map (u v : P.U.pt R) (φ : R →+* T) (i) :
    φ (P.lengthCoord u v i) = P.lengthCoord (u.map φ) (v.map φ) i := by
  simp [lengthCoord]

lemma length_nil {x : X.pt s} (hx : Dew x)
    (u v : P.U.pt R) (hu : P.j.pt u = x.val) (hv : P.j.pt v = (0 : X.pt s).val)
    (i) : IsNilpotent (P.lengthCoord u v i) := by
  apply dew_nil
  intro K _ φ
  have e : u.map φ = v.map φ := P.j.pt_injective (by
    rw [Scheme.pt.pt_map,Scheme.pt.pt_map,hu,hv]
    have z : X.map φ rfl x = X.map φ rfl 0 := (hx K φ).trans (map_zero _).symm
    simpa only [val_map] using congrArg AGp.pt.val z)
  rw [length_map,e,lengthCoord,sub_self]

variable [Finite ι]

lemma length_master (i) :
    P.lengthCoord (P.peek (a.start ι) P.palette.master)
      (P.peek (a.start ι) 0) i = MvPowerSeries.X i :=
  (P.coord ..).symm.trans (by rw [P.palette.show_master]; rfl)

lemma master_nil (φ : (a.ps ι).R →+* R) (e : (a.ps ι).s.map φ = s) :
    Dew (X.map φ e P.palette.master.val) ↔
      ∀ i, IsNilpotent (φ (MvPowerSeries.X i)) := by
  have j (x) : P.j.pt ((P.peek (a.start ι) x).map φ) = (X.map φ e x.val).val :=
    by rw [Scheme.pt.pt_map,j_peek,val_map]
  constructor
  · intro h i
    rw [← P.length_master,length_map]
    exact P.length_nil h _ _ (j _) ((j _).trans (by rw [AddSubgroup.coe_zero,map_zero])) _
  · intro h K _ σ
    let z := castSeed (𝟙 a) (0 : Pad ι a)
    have r : σ.comp φ = ((σ.comp φ).comp C).comp z.val := by
      rw [show z.val = constantCoeff from cast_zero_val]
      apply nil_ext
      · exact RingHom.ext (by intro; simp)
      · intro i; simp; exact ((h i).map σ).eq_zero
      · intro; simp
    have h0 := P.palette.cast_master (𝟙 a) 0
    rw [P.palette.zero] at h0
    have h0' : P.palette.master.val.val.map z.val = (0 : X.pt a.s).val :=
      (pour_val z _).symm.trans (congrArg (fun x => x.val.val) h0)
    rw [AGp.map_map]
    apply AGp.pt.ext
    rw [val_map,r,← Scheme.pt.map_map,h0']
    have es : a.s.map ((σ.comp φ).comp C) = s.map σ :=
      (Scheme.pt.map_map ..).symm.trans ((Scheme.pt.map_map (a.ps ι).s φ σ).symm.trans
        (congrArg (fun v => v.map σ) e))
    rw [← val_map _ es,map_zero]

lemma dew_master [IsLocalRing R] (r : a.R →+* R) (e : a.s.map r = s)
    {x : X.pt s} (hx : Dew x) :
    ∃! φ : (a.ps ι).R →+* R, φ.comp C = r ∧ P.palette.master.val.val.map φ = x.val := by
  let v := (P.peek (𝟙 a) 0).map r
  have hv : P.j.pt v = (0 : X.pt s).val := by
    unfold v
    rw [Scheme.pt.pt_map,j_peek,← val_map _ e,AddSubgroup.coe_zero,map_zero]
  have red (y : X.pt s) (hy : Dew y) :
      y.val.map (residue R) = (0 : X.pt s).val.map (residue R) := by
    rw [← val_map _ rfl, ← val_map _ rfl,hy _ _,map_zero]
  have jx : x.val.support ∈ Set.range P.j := by
    rw [← x.val.support_map (residue R),red x hx,Scheme.pt.support_map,← hv,Scheme.pt.support_pt]
    exact Set.mem_range_self _
  let u := x.val.lift P.j jx
  have hu : P.j.pt u = x.val := x.val.pt_lift ..
  have n := P.length_nil hx u v hu hv
  obtain ⟨φ,hφ,hX⟩ := nil_eval r _ n
  have hit (ψ : (a.ps ι).R →+* R) (hψ : ψ.comp C = r) :
      (a.ps ι).s.map ψ = s :=
    (Scheme.pt.map_map ..).trans (hψ.symm ▸ e)
  have start (ψ : (a.ps ι).R →+* R) (hψ : ψ.comp C = r) :
      (P.peek (a.start ι) 0).map ψ = v := by
    apply P.j.pt_injective
    rw [hv,Scheme.pt.pt_map,j_peek,← val_map _ (hit ψ hψ),AddSubgroup.coe_zero,map_zero]
  have hi (i) : IsNilpotent (φ (MvPowerSeries.X i)) := by rw [hX]; exact n i
  refine ⟨φ,⟨hφ,?_⟩,fun ψ h => nil_ext _ _ (h.1.trans hφ.symm) ?_ hi⟩
  · let w := (P.peek (a.start ι) P.palette.master).map φ
    let y := X.map φ (hit _ hφ) P.palette.master.val
    have hy : Dew y := (P.master_nil _ _).mpr hi
    have hw : P.j.pt w = y.val := by unfold w y; rw [Scheme.pt.pt_map,j_peek,val_map]
    suffices w = u by
      rw [← val_map _ (hit _ hφ)]
      exact hw.symm.trans (this ▸ hu)
    apply (P.e.etaleAt _).ext_local (p := residue R) rfl
    · apply P.j.pt_injective
      rw [Scheme.pt.pt_map,Scheme.pt.pt_map _ u,hw,hu,red x hx,red y hy]
    · apply pt_ext
      · rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp,P.over,
            Scheme.pt.pt_comp,Scheme.pt.pt_comp,hw,hu,y.property,x.property]
      · intro i
        have := hX i
        rw [← P.length_master,length_map,start φ hφ] at this
        exact sub_left_inj.mp this
  · intro i
    have e' : (P.peek (a.start ι) P.palette.master).map ψ = u :=
      P.j.pt_injective (by rw [hu,Scheme.pt.pt_map,j_peek,h.2])
    rw [hX, ← P.length_master,length_map,e',start ψ h.1]

end Panel

lemma Jar.lands (a : Jar S) [Nontrivial R] (φ : a.R →+* R) :
    ∃ (b : Jar S) (f : a ⟶ b) (l : b.R →+* R),
      l.comp f.val = φ ∧ Function.Injective l := by
  obtain ⟨b,f,hf,e⟩ := a.exists_quotient _ (RingHom.ker_ne_top φ)
  let q := RingHom.liftOfRightInverse (C := R) f.val (Function.surjInv hf)
    (Function.rightInverse_surjInv hf)
  let l := q ⟨φ,e.le⟩
  have h : l.comp f.val = φ := congrArg Subtype.val (q.symm_apply_apply ⟨φ,e.le⟩)
  refine ⟨b,f,l,h,(injective_iff_map_eq_zero l).mpr ?_⟩
  intro y hy
  obtain ⟨z,rfl⟩ := hf y
  rw [← RingHom.mem_ker,e,← h]
  exact hy

section Base

variable (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]

namespace Jar

abbrev stock : Jar (Sp O) := ⟨_,Sp.pt (.id O)⟩

variable {O}

lemma stock_map (s : (Sp O).pt R) :
    (stock O).s.map s.toRingHom = s := by simp [stock,Sp.pt_map]

def take (a : Jar (Sp O)) : stock O ⟶ a :=
  ⟨_,stock_map a.s⟩

lemma from_stock {s : (Sp O).pt R} {φ : (stock O).R →+* R}
    (h : (stock O).s.map φ = s) : φ = s.toRingHom := by
  simp [← h,stock,Sp.pt_map]

lemma from_stock_eq {a : Jar (Sp O)} (f : stock O ⟶ a) : f = a.take :=
  Pour.ext (from_stock f.along)

lemma take_comp {a b : Jar (Sp O)} (f : a ⟶ b) : a.take ≫ f = b.take :=
  from_stock_eq _

end Jar

lemma dew_lifts
    [IsLocalRing R] {G : AGp (Sp O)} [Smooth G.alg.π] {s : (Sp O).pt R}
    {x : G.pt s} (hx : Dew x) :
    ∃ (b : Jar (Sp O)) (y : Bulb G b) (φ : b.R →+* R) (e : b.s.map φ = s),
      Dew y.val ∧ G.map φ e y.val = x := by
  obtain ⟨ι,_,⟨P⟩⟩ := exists_panel (stock O) G
  obtain ⟨φ,c,e⟩ := (P.dew_master _ (stock_map s) hx).exists
  let a := (stock O).ps ι
  have g : a.s.map φ = s := (Scheme.pt.map_map ..).trans ((congrArg _ c).trans (stock_map s))
  have hit : G.map φ g P.palette.master.val = x := AGp.pt.ext ((val_map ..).trans e)
  have n := (P.master_nil _ g).mp (hit.symm ▸ hx)
  obtain ⟨b,q,l,rfl,i⟩ := a.lands φ
  have e' : b.s.map l = s := by rw [← q.along, Scheme.pt.map_map,g]
  refine ⟨b,relay G q P.palette.master,l,e', (P.master_nil _ q.along).mpr ?_,?_⟩
  · intro j
    obtain ⟨m,hm⟩ := n j
    exact ⟨m,i (by rw [map_pow,map_zero]; exact hm)⟩
  · exact (map_map _ q.along _ e' _).trans hit

lemma dew_directed
    [IsLocalRing R] {G : AGp (Sp O)} [Smooth G.alg.π] {s : (Sp O).pt R}
    {x : G.pt s} (hx : Dew x)
    {b b' : Jar (Sp O)} {y : Bulb G b} {y' : Bulb G b'}
    {φ : b.R →+* R} {φ' : b'.R →+* R} {e : b.s.map φ = s} {e' : b'.s.map φ' = s}
    (h : G.map φ e y.val = x) (h' : G.map φ' e' y'.val = x) :
    ∃ (a : Jar (Sp O)) (z : Bulb G a) (f : a ⟶ b) (g : a ⟶ b'),
      relay G f z = y ∧ relay G g z = y' ∧ φ.comp f.val = φ'.comp g.val := by
  obtain ⟨ι,_,⟨P⟩⟩ := exists_panel (stock O) G
  refine ⟨_,_,_,_,P.palette.cast_master b.take y,P.palette.cast_master b'.take y',?_⟩
  have hit {b : Jar (Sp O)} {y : Bulb G b} {φ : b.R →+* R} {e : b.s.map φ = s}
      (h : G.map φ e y.val = x) (f : (stock O).ps ι ⟶ b)
      (hf : relay G f P.palette.master = y) :
      (φ.comp f.val).comp MvPowerSeries.C = s.toRingHom ∧
      P.palette.master.val.val.map (φ.comp f.val) = x.val := by
    subst y
    refine ⟨from_stock ((Scheme.pt.map_map ..).symm.trans ?_),?_⟩
    · change ((stock O).ps ι).s.map _ = _
      rw [← Scheme.pt.map_map,f.along,e]
    · rw [← h,val_map,val_relay,pour_val,Scheme.pt.map_map]
  exact (P.dew_master _ (stock_map s) hx).unique
    (hit h _ (P.palette.cast_master _ _)) (hit h' _ (P.palette.cast_master _ _))

end Base
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
