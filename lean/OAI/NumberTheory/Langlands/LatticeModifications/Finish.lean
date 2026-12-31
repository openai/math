module

public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData.Trip
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Track
import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.HasRankExact
import OAI.NumberTheory.Langlands.AG.Space.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.VAlignment
import OAI.NumberTheory.Langlands.LatticeModifications.GluePoint
import OAI.NumberTheory.Langlands.LatticeModifications.ChainPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPoints

@[expose] public section
noncomputable section

/-!
# Reaching a given path by travel

Given adapted frames on the legs, manufacture matrices, with optional
specification of auxiliary blocks. In particular we always can over
local rings.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open AG
open _root_.OAI.NumberTheory.Langlands.Witt

variable {p n : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {E : Type}
  {P : Profile n E} {l m k : ℕ∞}

namespace VertexData

variable [ZeroCast A p] [PerfectRing A p]

private lemma make {c : Chain p P.word A} (hs : c.src = Lats.std p n E A)
    (edges : ∀ i : P.Leg, ∃ g,
      Lats.ofFrame g = c.v i.castSucc ∧
      Lats.ofFrame (g * (P.word.get i).diag (Lat.power p A 1)) = c.v i.succ)
    (u : P.VertexData (WittVector p A)) :
    ∃ x : P.VertexData (WittVector p A), x.steps = c ∧
      ∀ j, x.before (.inr j) = u.before (.inr j) := by
  choose g hg he using edges
  let v : P.Vertex → Gauge n E (Ghost p A) := Fin.cases 1
    (fun i => g i * (P.word.get i).diag (Lat.power p A 1))
  have hv (i) : Lats.ofFrame (v i) = c.v i := by
    cases i using Fin.cases with
    | zero => simpa [v,c.v_zero] using hs.symm
    | succ i => exact he i
  choose r hr using fun i => (Lats.ofFrame_eq_iff ..).mp ((hv _).trans (hg i).symm)
  let x : P.VertexData (WittVector p A) :=
    ((fun
      | .inl i => r i
      | .inr j => u.before (.inr j)),1)
  refine ⟨x,?_,fun _ => rfl⟩
  have hw (i) : x.walker i = v i := by
    induction i using Fin.induction with
    | zero => rw [walker_zero]; rfl
    | succ i ih =>
      rw [walker_succ,ih,show x.before (.inl i) = r i from rfl,hr]; rfl
  have vx (i : P.Vertex) : x.steps.v i = c.v i := by rw [steps_v,hw,hv]
  refine Path.ext fun i => ?_
  by_cases h : i < P.word.length + 1
  · exact vx ⟨i,h⟩
  · rw [Path.v_last _ i (by omega),Path.v_last _ i (by omega)]
    simpa [Path.v_last] using vx (Fin.last _)

lemma exists_steps [IsLocalRing A] {c : Chain p P.word A}
    (hs : c.src = Lats.std p n E A)
    (u : P.VertexData (WittVector p A)) :
    ∃ x : P.VertexData (WittVector p A), x.steps = c ∧
      ∀ j, x.before (.inr j) = u.before (.inr j) :=
  make hs (fun i => (Lats.edge_iff_exists_frame ..).mp (c.edge i i.isLt)) u

end VertexData

namespace VertexData

variable {R : Type} [CommRing R]

/-- Right edit of the final frame. -/
def finish (x : P.VertexData R) (g : Gauge n E R) : P.VertexData R :=
  (x.before,x.last * g)

lemma finish_before (x : P.VertexData R) (g) : (x.finish g).before = x.before := rfl

lemma finish_one (x : P.VertexData R) : x.finish 1 = x := by
  rw [finish,mul_one]

lemma map_finish {B : Type} [CommRing B] (f : R →+* B) (x : P.VertexData R) (g) :
    map f (x.finish g) = (map f x).finish (Gauge.map f g) :=
  ext (fun _ => rfl) (map_mul (Gauge.map f) x.last g)

variable (x : P.VertexData (WittVector p A))

lemma finish_walker (g) (i) : (x.finish g).walker i = x.walker i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih => rw [walker_succ,walker_succ,ih,finish_before]

lemma finish_finisher (g) :
    (x.finish g).finisher = x.finisher * Gauge.map (algebraMap _ _) g := by
  rw [finisher_eq,finisher_eq,finish_walker,mul_assoc,←map_mul]; rfl

variable [ZeroCast A p] [PerfectRing A p]

lemma finish_steps (g) : (x.finish g).steps = x.steps := by
  have v (i : P.Vertex) : (x.finish g).steps.v i = x.steps.v i := by
    rw [steps_v,steps_v,finish_walker]
  refine Path.ext fun i => ?_
  by_cases h : i < P.word.length + 1
  · exact v ⟨i,h⟩
  · rw [Path.v_last _ i (by omega),Path.v_last _ i (by omega)]
    simpa [Path.v_last] using v (Fin.last _)

lemma exists_finish {w : Gauge n E (Ghost p A)}
    (h : Lats.ofFrame w = x.steps.tgt) :
    ∃ g, (x.finish g).finisher = w := by
  rw [steps_tgt] at h
  simp only [finish_finisher]
  exact (Lats.ofFrame_eq_iff ..).mp h.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData

/-!
# Lifting auxiliary lamps
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape.Far

section
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] {n d : ℕ}

private lemma split [IsLocalRing R] (hr : HasRank R M d) (x : QuotientPoint R M n) :
    ∃ e : M ≃ₗ[R] ((Fin (d-n) → R) × (Fin n → R)),
      ∀ v, v ∈ x.kernel ↔ (e v).2 = 0 := by
  have := x.hasRank.projective
  obtain ⟨s,hs⟩ := Module.projective_lifting_property _ LinearMap.id x.kernel.mkQ_surjective
  obtain ⟨e,_,he⟩ := (LinearMap.exact_subtype_mkQ x.kernel).splitSurjectiveEquiv
    x.kernel.injective_subtype ⟨s,hs⟩
  obtain ⟨b⟩ := HasRank.local_basis (ι := Fin (d-n)) (M:=x.kernel)
    (by simpa using hr.of_quotient x.hasRank)
  obtain ⟨c⟩ := HasRank.local_basis (ι := Fin n) (M:= M ⧸ x.kernel)
    (by simpa using x.hasRank)
  refine ⟨e.trans (b.equivFun.prodCongr c.equivFun),fun v => ?_⟩
  change _ ↔ c.equivFun (e v).2 = 0
  have eq : x.kernel.mkQ v = (e v).2 := LinearMap.congr_fun he v
  rw [map_eq_zero_iff _ c.equivFun.injective, ←eq]
  exact (Submodule.Quotient.mk_eq_zero _).symm

private lemma move [IsLocalRing R] (hr : HasRank R M d) (x y : QuotientPoint R M n) :
    ∃ e : M ≃ₗ[R] M, ∀ v, v ∈ x.kernel ↔ e v ∈ y.kernel := by
  obtain ⟨a,ha⟩ := split hr x
  obtain ⟨b,hb⟩ := split hr y
  exact ⟨a.trans b.symm,fun _ => by simp [ha,hb]⟩

end

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k} {n : ℕ}

lemma exists_dimmer [IsLocalRing A] (x : ProjSpace (pt k) (Fin (n+1)) A) :
    ∃ g, dimmer g = x := by
  rcases x with ⟨⟨⟩,x⟩
  let f := Finsupp.linearEquivFunOnFinite A A (Fin (n+1))
  obtain ⟨e,he⟩ := move ((HasRank.pi A _).equiv f.symm) x (dimmer (A:=A) (n:=n) 1).pt
  obtain ⟨g,hg⟩ := MatUnit.aut.surjective (f.symm.trans (e.trans f))
  refine ⟨g⁻¹,?_⟩
  unfold dimmer
  erw [Grass.Point.mk.injEq,heq_iff_eq]
  refine ⟨rfl,QuotientPoint.ext (Submodule.ext fun v => ?_)⟩
  rw [he]
  change MatUnit.aut (g⁻¹)⁻¹ (f v) 0 = 0 ↔ MatUnit.aut 1⁻¹ (f (e v)) 0 = 0
  simp [hg]

variable {p : ℕ} [Fact p.Prime] [ZeroCast A p]

lemma lift_witt (g : MatUnit n A) :
    ∃ a : MatUnit n (WittVector p A), MatUnit.map WittVector.constantCoeff a = g := by
  let m := g.val.map (WittVector.teichmuller p)
  have e : WittVector.constantCoeff.mapMatrix m = g.val :=
    Matrix.ext fun _ _ => WittVector.teichmuller_coeff_zero p _
  have h : IsUnit m := by
    rw [Matrix.isUnit_iff_isUnit_det,WittVector.isUnit_iff_coeff_zero]
    change IsUnit (WittVector.constantCoeff m.det)
    rw [RingHom.map_det,e,← Matrix.isUnit_iff_isUnit_det]
    exact g.isUnit
  exact ⟨h.unit,Units.ext e⟩

end Shape.Far

namespace Shape
open Profile

variable {R : Roster} (S : Shape R) {A : R.Alg} [PerfectRing A R.p]

lemma exists_lamps [IsLocalRing A] (v : (j : S.Aux) → S.auxSlot j A) :
    ∃ x, ∀ j, S.lamp j x = v j := by
  choose g hg using fun j => Far.exists_dimmer ((perfection.proj ..).app (v j))
  choose b hb using fun j => Far.lift_witt (p:=R.p) (g j)
  let x : S.Matrices (WittVector R.p A) := fun i =>
    ((fun
      | .inl _ => 1
      | .inr j => fun _ => b ⟨i,j⟩),1)
  refine ⟨x,fun j => (perfection.proj_bijective R.p).1 ?_⟩
  rw [proj_lamp,← hg j,← hb j]
  rfl

lemma lamp_congr (j : S.Aux) {x y : S.Matrices (WittVector R.p A)}
    (e : (x j.1).before (.inr j.2) = (y j.1).before (.inr j.2)) :
    S.lamp j x = S.lamp j y := by
  apply (perfection.proj_bijective R.p).1
  rw [proj_lamp,proj_lamp,backLamp,backLamp,e]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

/-!
# The fiber over paths

For trim depth positive, `finish` (varying just the closing frame) is
a torsor chart on this fiber, calibrated by `JetW`. Also travel to
the whole trim is surjective on perfect local tests.
-/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space

namespace Shape
open Profile Baton
open Gauge (trunc)

variable {R : Roster} {S : Shape R} {A B : R.Alg} {l m : ℕ∞}
  [PerfectRing A R.p] [PerfectRing B R.p]

abbrev visages (S : Shape R) := S.hall (fun i => chain R.p R.k (S.profile i).word)

def visage (S : Shape R) (m : ℕ∞) : S.trim m ⟶ S.visages :=
  S.seat m ≫ S.hallMap (fun _ => returnLeg.path ..)

def finish (x : S.WMat A) (g : Guides R A) : S.WMat A :=
  fun i => (x i).finish (g i)

omit [PerfectRing A R.p] in
lemma finish_one (x : S.WMat A) : finish x 1 = x :=
  funext fun _ => VertexData.finish_one _

omit [PerfectRing A R.p] [PerfectRing B R.p] in
lemma map_finish (f : A →+* B) (x : S.WMat A) (g : Guides R A) :
    Matrices.map (WittVector.map f) (finish x g) =
      finish (Matrices.map (WittVector.map f) x)
        (fun i => Gauge.map (WittVector.map f) (g i)) :=
  funext fun _ => VertexData.map_finish ..

lemma lamp_finish (x : S.WMat A) (g : Guides R A) (j) :
    S.lamp j (finish x g) = S.lamp j x :=
  S.lamp_congr _ rfl

lemma visage_track (x : S.WMat A) :
    (S.visage m).app (S.track m x) = (fun i => (x i).steps.pt,fun j => S.lamp j x) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma visage_track_finish (x : S.WMat A) (g : Guides R A) :
    (S.visage m).app (S.track m (finish x g)) = (S.visage m).app (S.track m x) := by
  rw [visage_track,visage_track]
  simp only [lamp_finish]
  simp only [finish,VertexData.finish_steps]

lemma finish_aligned (x : S.WMat A) (g : Guides R A) :
    Aligned m (finish x g) x 1 g where
  path i := by simp [finish,VertexData.finish_steps,Chain.gauge_one]
  clutch i := by simp [finish,VertexData.finish_finisher]
  lamp := lamp_finish x g

lemma track_finish_iff (x : S.WMat A) (g h : Guides R A) :
    S.track m (finish x g) = S.track m (finish x h) ↔
      ∀ i, trunc m (g i) = trunc m (h i) := by
  rw [← aligned_one]
  constructor
  · intro e i
    have t := e.clutch i
    simp only [Pi.one_apply,map_one,one_mul,mul_one,finish,VertexData.finish_finisher] at t
    exact (isoJet.pt_mul_witt_eq _).mp t
  · intro t
    exact {
      path := fun i => by simp [finish,VertexData.finish_steps,Chain.gauge_one]
      clutch := fun i => by simp [finish,VertexData.finish_finisher,isoJet.pt_mul_witt_eq,t]
      lamp := fun j => by rw [lamp_finish,lamp_finish]
    }

private lemma reach_finish (hm : 0 < m) (x : S.WMat A)
    (i : R.I) (z : S.ret m i A)
    (hb : z.base = latSpace.std _ _ _ _)
    (hp : (x i).steps.pt = z.path) :
    ∃ g, ((x i).finish g).reach R.σ m = z := by
  rcases z with ⟨b,p,c,hsrc,hstart,hfin⟩
  change b = _ at hb; subst b
  change _ = p at hp; subst p
  obtain ⟨w,rfl⟩ := isoJet.exists_pt_of_src hm c (L := Lats.std _ _ _ A)
    (by rw [Lats.pt_std]; exact hstart)
  rw [isoJet.tgt_pt,Chain.pt_tgt] at hfin
  obtain ⟨g,hg⟩ := VertexData.exists_finish (x i) (w:=w) (by
    rw [Lats.ofFrame_eq]; exact Lats.pt_bijective.injective hfin)
  refine ⟨g,?_⟩
  unfold VertexData.reach
  erw [returnLeg.Point.mk.injEq]
  simp [hg,VertexData.finish_steps]

lemma exists_finish (hm : 0 < m) (x : S.WMat A) (z : S.trim m A)
    (e : (S.visage m).app (S.track m x) = (S.visage m).app z) :
    ∃ g, S.track m (finish x g) = z := by
  rcases z with ⟨⟨⟨z,v⟩,_⟩,he⟩
  rw [visage_track] at e
  choose g hg using fun i => reach_finish hm x i (z i)
    (congrFun he i) (congrArg (fun y => y.1 i) e)
  exact ⟨g,Subtype.ext (Prod.ext (Prod.ext (funext hg)
    ((funext (lamp_finish x g)).trans (congrArg Prod.snd e))) rfl)⟩

def HasStd (v : S.visages A) : Prop :=
  ∀ i, (v.1 i).src = latSpace.std _ _ _ A

omit [PerfectRing A R.p] in
lemma hasStd (z : S.trim m A) : HasStd ((S.visage m).app z) := by
  intro i
  let q := z.1.1.1 i
  have b : q.base = latSpace.std _ _ _ _ := congrFun z.2 i
  exact q.src.trans (by rw [b,latSpace.F_std])

lemma reach_visage [IsLocalRing A] (v : S.visages A) (h : HasStd v) :
    ∃ x : S.WMat A, (∀ i, (x i).steps.pt = v.1 i) ∧ ∀ j, S.lamp j x = v.2 j := by
  choose c hc using fun i => Chain.pt_bijective.surjective (v.1 i)
  have hs (i) : (c i).src = Lats.std _ _ _ _ := Lats.pt_bijective.injective (by
    rw [←Chain.pt_src,Lats.pt_std,hc]; exact h i)
  obtain ⟨u,hu⟩ := S.exists_lamps v.2
  choose x hx ha using fun i => VertexData.exists_steps (hs i) (u i)
  exact ⟨x,fun i => by rw [hx,hc],fun j => (S.lamp_congr _ (ha _ _)).trans (hu j)⟩

lemma track_surj [IsLocalRing A] (hm : 0 < m) (z : S.trim m A) :
    ∃ x, S.track m x = z := by
  obtain ⟨x,hx,ha⟩ := reach_visage _ (hasStd z)
  obtain ⟨g,e⟩ := exists_finish hm x z (by
    rw [visage_track]; exact Prod.ext (funext hx) (funext ha))
  exact ⟨_,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
