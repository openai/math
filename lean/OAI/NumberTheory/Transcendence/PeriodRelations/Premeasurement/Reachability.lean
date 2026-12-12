module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Construction
public import OAI.NumberTheory.Transcendence.Geo.Affine.Marked
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite
public import OAI.NumberTheory.Transcendence.Geo.Gauge.FinBasis
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Endpoints
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.Sub
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.Geo.Affine.PairInduction
public import OAI.NumberTheory.Transcendence.Geo.Affine.CellCover
public import OAI.NumberTheory.Transcendence.MumfordTate.M.AffineGood
public import OAI.NumberTheory.Transcendence.Geo.PD.Perfect
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.CellCover
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine
import OAI.NumberTheory.Transcendence.Geo.An.Eval
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Compactification
import OAI.NumberTheory.Transcendence.Geo.Betti.Turn
import OAI.NumberTheory.Transcendence.Geo.Gauge.Propagate
import OAI.NumberTheory.Transcendence.Geo.Betti.ProdBound
import Mathlib.Topology.Separation.Connected
import OAI.NumberTheory.Transcendence.Geo.Smooth.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmAn
import OAI.NumberTheory.Transcendence.Geo.Gauge.PairCover
import OAI.NumberTheory.Transcendence.Geo.Resolution.Dimension
import OAI.NumberTheory.Transcendence.Geo.An.Arrow
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import OAI.NumberTheory.Transcendence.Geo.Smooth.ProdOpen

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine
open Cell Groups
open TopAffine (PairVertex PairInduction Suspension SuspensionModel SuspensionTransfer)

variable {K : Type} [Field K] {s : K →+* ℂ}

local notation "τ" => GSys.tate s
local notation "𝟙ᵣ" => RSys.unit ⊤ (Gauge s)
local notation "σ" => Sp.pt s

/-! ## Good -/
section
open SFT

variable {A B : SchFT K} {d e : ℤ}

variable (s) in
lemma exists_good (A : SchFT K) [Smooth A.π] [IsAffine A.X]
    [PathConnectedSpace (A.pt σ)] : ∃ d, Good s A d :=
  have := connected_of_an σ A
  ⟨_, ‹_›, ‹_›, ‹_›, fun x => congrArg _ (rdim_constant σ A x (Classical.ofNonempty))⟩

lemma Good.nonneg (ha : Good s A d) : 0 ≤ d := by
  have := ha.connected
  have := connected_of_an σ A
  rw [← ha.dim Classical.ofNonempty]
  positivity

lemma Good.prod (ha : Good s A d) (hb : Good s B e) : Good s (A.prod B) (d+e) := by
  obtain ⟨_,_,_,hd⟩ := ha
  obtain ⟨_,_,_,he⟩ := hb
  exact ⟨inferInstance, prod_isAffine _ _,
    (prodPtHomeo A B σ).symm.surjective.pathConnectedSpace (Homeomorph.continuous _),
    fun x => by rw [rdim_prod, Nat.cast_add, hd, he]⟩

lemma good_base : Good s (base (Sp K)) 0 := by
  have : Nonempty ((base (Sp K)).pt σ) := ⟨basePt σ⟩
  exact ⟨inferInstanceAs (Smooth (𝟙 _)), inferInstanceAs (IsAffine (Sp K)), inferInstance,
    fun x => by rw [rdim_base]; rfl⟩

lemma good_gm : Good s (Gm K) 1 :=
  ⟨inferInstance, inferInstance,
    (Gm.anHomeomorph σ).symm.surjective.pathConnectedSpace (Homeomorph.continuous _),
    fun x => by rw [Gm.rdim_π]; rfl⟩

end

/-! ## Reach -/
section
variable (s)

/-- Padding surface. -/
def Padding : Prop :=
  ∃ (S W : SchFT K) (D : Unit → S.X.IdealSheafData) (j : W ⟶ S),
    Good s S 2 ∧ Inside 𝟙ᵣ S 2 1 ∧ S.π.SNC D ∧ IsOpenImmersion j.hom ∧
    Set.range j.hom = ((D ()).support : Set S.X)ᶜ ∧
    ∀ i : ℤ, 2 ≤ i → Subsingleton ((single W).HB (Sp.pt s) ℚ i)

end

/-! ## ReachOps -/
section
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {Y : GSys s m} {Z : GSys s n} {A B : SchFT K} {d e i j t u : ℤ}

namespace Inside

lemma basis (hy : Inside Y A i t) (b : (single A).BBasis s i n) :
    Y.Subquotient (((single A).gsys s i b).tateTwist τ t) := by
  obtain ⟨_,_,_,b',h⟩ := hy
  exact h.trans ((isomorphic_gsys_basis s b' b).subquotient.tateTwist τ t)

lemma subquot (hy : Inside Y A i t) (h : Z.Subquotient Y) : Inside Z A i t := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  exact ⟨_,_,_,b,h.trans hb⟩

lemma twist (hy : Inside Y A i t) (a : ℤ) : Inside (Y.tateTwist τ a) A i (t+a) := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  refine ⟨_,inferInstance,inferInstance,b,?_⟩
  rw [RSys.tateTwist_add]
  exact hb.tateTwist τ a

lemma self (b : (single A).BBasis s i n) : Inside ((single A).gsys s i b) A i 0 :=
  ⟨_,_,_,b,by rw [RSys.tateTwist_zero]; exact .refl _⟩

lemma unit : Inside 𝟙ᵣ (SFT.base (Sp K)) 0 0 := by
  rw [← gsys_unit s (unitBBasis s)]
  exact self _

lemma gm : Inside 𝟙ᵣ (Gm K) 1 1 := by
  refine ⟨_,inferInstance,inferInstance,Gm.hbBasis (Sp.pt s) ℚ,?_⟩
  change (𝟙ᵣ).Subquotient ((GSys.lefschetz s).tateTwist (GSys.lefschetz s).dual 1)
  rw [RSys.tateTwist_one, RSys.lineTwist_dual_self]
  exact .refl _

variable [HBFinite]

lemma mono (hy : Inside Y A i t) (f : B ⟶ A)
    (hf : Function.Injective (Betti.pullH ℚ (f.an (Sp.pt s)) i)) :
    Inside Y B i t := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  exact ⟨_,_,_,finBBasis ..,hb.trans ((subquotient_gsys_single s f b _ hf).tateTwist τ t)⟩

lemma sum (hy : Inside Y A i t) (hz : Inside Z B i t)
    [Nonempty (A.pt (Sp.pt s))] [Nonempty (B.pt (Sp.pt s))] (hi : i ≠ 0) :
    Inside (Y.sum Z) (A.prod B) i t := by
  obtain ⟨_,_,_,a,ha⟩ := hy
  obtain ⟨_,_,_,b,hb⟩ := hz
  refine ⟨_,inferInstance,inferInstance,finBBasis ..,(ha.sum hb).trans ?_⟩
  rw [RSys.sum_tateTwist]
  exact (subquotient_gsys_sum s hi a b _).tateTwist τ t

variable [KunB]

lemma tens (hy : Inside Y A i t) (hz : Inside Z B j u) :
    Inside (Y.tens Z) (A.prod B) (i+j) (t+u) := by
  obtain ⟨_,_,_,a,ha⟩ := hy
  obtain ⟨_,_,_,b,hb⟩ := hz
  refine ⟨_,inferInstance,inferInstance,finBBasis ..,(ha.tens hb).trans ?_⟩
  rw [RSys.tens_tateTwist]
  exact (subquotient_gsys_prod s rfl a b _).tateTwist τ _

lemma mul (hy : Inside Y A i t) (hz : Inside 𝟙ᵣ B j u) :
    Inside Y (A.prod B) (i+j) (t+u) := by
  have iso := RSys.isomorphic_reindex (Y.tens 𝟙ᵣ) (Equiv.prodPUnit m)
  rw [← RSys.lineTwist_eq_tens, RSys.lineTwist_unit] at iso
  exact (hy.tens hz).subquot iso.symm.subquotient

end Inside

lemma Padding.hit (pad : Padding s) : Hit 𝟙ᵣ 2 2 1 := by
  obtain ⟨_,_,_,_,hs,h,-⟩ := pad
  exact ⟨_,hs,h⟩

namespace Hit

lemma subquot (hy : Hit Y d i t) (h : Z.Subquotient Y) : Hit Z d i t := by
  obtain ⟨_,ha,hb⟩ := hy
  exact ⟨_,ha,hb.subquot h⟩

lemma twist (hy : Hit Y d i t) (a : ℤ) : Hit (Y.tateTwist τ a) d i (t+a) := by
  obtain ⟨_,ha,hb⟩ := hy
  exact ⟨_,ha,hb.twist a⟩

lemma unit : Hit 𝟙ᵣ 0 0 0 :=
  ⟨_,good_base,.unit⟩

lemma gm : Hit 𝟙ᵣ 1 1 1 :=
  ⟨_,good_gm,.gm⟩

lemma reach (hy : Hit Y d i t) : Reach Y :=
  ⟨_,_,_,hy⟩

variable [HBFinite]

lemma sum (hy : Hit Y d i t) (hz : Hit Z e i t) (hi : i ≠ 0) :
    Hit (Y.sum Z) (d+e) i t := by
  obtain ⟨_,ha,ha'⟩ := hy
  obtain ⟨_,hb,hb'⟩ := hz
  have := ha.connected
  have := hb.connected
  exact ⟨_,ha.prod hb,ha'.sum hb' hi⟩

variable [KunB]

lemma tens (hy : Hit Y d i t) (hz : Hit Z e j u) :
    Hit (Y.tens Z) (d+e) (i+j) (t+u) := by
  obtain ⟨_,ha,ha'⟩ := hy
  obtain ⟨_,hb,hb'⟩ := hz
  exact ⟨_,ha.prod hb,ha'.tens hb'⟩

lemma mul (hy : Hit Y d i t) (hz : Hit 𝟙ᵣ e j u) :
    Hit Y (d+e) (i+j) (t+u) := by
  obtain ⟨_,ha,ha'⟩ := hy
  obtain ⟨_,hb,hb'⟩ := hz
  exact ⟨_,ha.prod hb,ha'.mul hb'⟩

lemma pad_unit (pad : Padding s) (h₁ : t ≤ i) (h₂ : i ≤ t+t) :
    Hit 𝟙ᵣ i i t := by
  induction t, show 0 ≤ t by omega using Int.leInduction generalizing i with
  | base =>
    obtain rfl : i = 0 := by omega
    exact unit
  | succ t _ ih =>
    by_cases h : t+1 = i
    · subst i
      exact (ih le_rfl (by omega)).mul gm
    · rw [show i = (i-2)+2 by omega]
      exact (ih (by omega) (by omega)).mul pad.hit

lemma pad (pd : Padding s) (hy : Hit Y d i t) (h₁ : u-t ≤ j-i) (h₂ : j-i ≤ (u-t)+(u-t)) :
    Hit Y (d+(j-i)) j u := by
  simpa using hy.mul (pad_unit pd h₁ h₂)

end Hit

namespace Reach

lemma unit : Reach 𝟙ᵣ := Hit.unit.reach

lemma single_of_good (ha : Good s A d) (b : (single A).BBasis s i n) :
    Reach ((single A).gsys s i b) :=
  ⟨_,_,_,_,ha,.self b⟩

lemma single [Smooth A.π] [IsAffine A.X] [PathConnectedSpace (A.pt (Sp.pt s))]
    (b : (single A).BBasis s i n) :
    Reach ((single A).gsys s i b) := by
  obtain ⟨_,ha⟩ := exists_good s A
  exact single_of_good ha b

lemma subquot (hy : Reach Y) (h : Z.Subquotient Y) : Reach Z := by
  obtain ⟨_,_,_,h'⟩ := hy
  exact (h'.subquot h).reach

lemma twist (hy : Reach Y) (a : ℤ) : Reach (Y.tateTwist τ a) := by
  obtain ⟨_,_,_,h⟩ := hy
  exact (h.twist a).reach

variable [HBFinite] [KunB]

lemma tens (hy : Reach Y) (hz : Reach Z) : Reach (Y.tens Z) := by
  obtain ⟨_,_,_,h⟩ := hy
  obtain ⟨_,_,_,h'⟩ := hz
  exact (h.tens h').reach

lemma eventual (pd : Padding s) (hy : Reach Y) :
    ∀ᶠ a : ℤ in Filter.atTop, ∃ d, Hit Y d (4*a+1) (3*a+2) := by
  obtain ⟨d,i,t,h⟩ := hy
  filter_upwards [Filter.eventually_ge_atTop (max (i-t+1) (max (2*t-i) 0))] with a ha
  exact ⟨_,h.pad pd (by omega) (by omega)⟩

lemma sum (pd : Padding s) (hy : Reach Y) (hz : Reach Z) : Reach (Y.sum Z) := by
  obtain ⟨a,⟨_,h⟩,⟨_,h'⟩,ha⟩ := ((eventual pd hy).and
    ((eventual pd hz).and (Filter.eventually_gt_atTop 0))).exists
  exact (h.sum h' (by omega)).reach

end Reach

end

/-! ## Endpoints -/
section
open Polynomial SFT Set

namespace Interval
private def poly : Polynomial K := Polynomial.X * (Polynomial.X - 1)
private def I : (A1 K).X.IdealSheafData := Sp.ideal (Ideal.span {poly})
private abbrev f := (A1 K).closedImm I

private abbrev D := (A1 K).closedSub I

private lemma sep : (poly (K:=K)).Separable := by
  refine ⟨-4, 2*Polynomial.X - 1, ?_⟩
  simp [poly]
  ring

private lemma mem (x : (A1 K).pt σ) :
    x.1.support ∈ range f.hom ↔ A1.ptEquiv σ x = 0 ∨ A1.ptEquiv σ x = 1 := by
  rw [closedImm_hom, Scheme.IdealSheafData.range_subschemeι,
    A1.ptEquiv_apply, A1.evalΓ_coord]
  change x.1.support ∈ I.support ↔ _
  rw [I, Sp.mem_support_ideal, Ideal.span_singleton_le_iff_mem, Sp.support_asIdeal_field,
    RingHom.mem_ker, poly, map_mul, map_sub, map_one, mul_eq_zero, sub_eq_zero]

variable (s)
private lemma endpoint (r : K) (hr : r = 0 ∨ r = 1) :
    ∃ p : base (Sp K) ⟶ D, A1.ptEquiv σ (f.pt (p.pt (basePt σ))) = s r := by
  have : AlgebraicGeometry.IsReduced (base (Sp K)).X :=
    inferInstanceAs (AlgebraicGeometry.IsReduced (Sp K))
  let x := basePt σ
  have val : A1.ptEquiv σ ((A1.sectionOf r).pt x) = s r := by simp
  obtain ⟨p,hp⟩ := exists_lift_of_reduced (A1.sectionOf r) f (by
    rintro _ ⟨y,rfl⟩
    obtain rfl : y = x.1.support := Subsingleton.elim (α := Sp K) _ _
    exact (mem ((A1.sectionOf r).pt x)).mpr (by rw [val]; rcases hr with rfl|rfl <;> simp))
  exact ⟨p, by rw [← pt_comp,hp]; exact val⟩

end Interval
open _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine.Interval

variable (s)
lemma exists_endpoints [HBFinite] [PathConnectedSpace ((A1 K).pt σ)] :
    ∃ I : (A1 K).X.IdealSheafData, (A1 K).π.SNC (fun _ : Unit => I) ∧
      ∀ {n : Type} [DecidableEq n] [Fintype n]
        (b : (Cell.pair ((A1 K).closedImm I)).BBasis s 1 n),
        (𝟙ᵣ).Subquotient ((Cell.pair ((A1 K).closedImm I)).gsys s 1 b) := by
  refine ⟨I,Sp.snc_polynomial poly sep,?_⟩
  intro n _ _ b
  obtain ⟨p,hp⟩ := endpoint s 0 (.inl rfl)
  obtain ⟨q,hq⟩ := endpoint s 1 (.inr rfl)
  refine unit_subquotient_pair s f p q ?_ (PathConnectedSpace.joined ..) b
  rintro ⟨γ⟩
  let g := A1.ptEquiv σ ∘ f.pt ∘ γ
  have hg : Continuous g :=
    (A1.anHomeomorph σ).continuous.comp ((f.an σ).continuous.comp γ.continuous)
  apply (isPreconnected_range hg).infinite_of_nontrivial
    ⟨_,mem_range_self 0,_,mem_range_self 1,by simp [g,hp,hq]⟩
  refine ((finite_singleton (1 : ℂ)).insert 0).subset ?_
  rintro _ ⟨t,rfl⟩
  exact (mem (f.pt (γ t))).mp (mem_range_self (γ t).val.support)

end

/-! ## Padding -/
section
open TopAffine.PairVertex

variable [CharZero K] [HBFinite] [KunB]

lemma inside_of_suspension (h : SuspensionTransfer)
    {n : Type} [DecidableEq n] [Fintype n] {Y : GSys s n}
    {X D W : SchFT K} (f : W ⟶ X) [IsClosedImmersion f.hom]
    {d : D ⟶ X} [IsClosedImmersion d.hom] (S : Suspension d) (i t : ℤ)
    (e : Set.range f.hom = Set.range d.hom)
    (hf : Y.Subquotient (((pair f).gsys s i ((pair f).finBBasis s i)).tateTwist τ t)) :
    Inside Y S.space (i+1) (t+1) := by
  let b := (single S.space).finBBasis s (i+1)
  let Z := ((single S.space).gsys s (i+1) b).tateTwist τ (t+1)
  have hZ : ((PairVertex.of f i t).canon s).Subquotient Z := by
    apply h (canon_propagates s (fun {_} _ _ Y => Y.Subquotient Z) (fun h₁ h₂ => h₂.trans h₁))
      d S ∅ f i t isClosed_empty (by rw [Set.union_empty,e])
    intro R r _ hr
    have he : IsEmpty R.X := ⟨fun x => (show r.hom x ∈ S.q.hom ⁻¹' ∅ from
      by rw [← hr]; exact Set.mem_range_self _)⟩
    exact (PairVertex.of r (i+1) (t+1)).canon_empty s b
  exact ⟨_,_,_,b,hf.trans hZ⟩

theorem exists_padding :
    SuspensionTransfer → SuspensionModel → WeakLefschetz.Affine → Padding s := by
  intro h model wl
  have : ContractibleSpace ((A1 K).pt σ) := (A1.anHomeomorph σ).contractibleSpace
  have ha : Good s (A1 K) 1 :=
    ⟨inferInstance,inferInstance,inferInstance,fun x => by rw [A1.rdim_π]; rfl⟩
  have hw := ha.prod good_gm
  obtain ⟨I,hI,hi⟩ := exists_endpoints s
  obtain ⟨S,E,aff,conn,snc,rng,-⟩ := model s (A1 K) _ hI ()
  have := snc.smooth
  have sin : Inside 𝟙ᵣ S.space 2 1 :=
    inside_of_suspension h _ S 1 0 rfl (by rw [RSys.tateTwist_zero]; exact hi _)
  refine ⟨_,_,E,S.k,⟨‹_›,aff,conn,?_⟩,sin,snc, inferInstance,rng,?_⟩
  · have := hw.connected
    have := SFT.connected_of_an σ ((A1 K).prod (Gm K))
    intro y
    obtain ⟨x⟩ := (inferInstance : Nonempty ((A1 K).prod (Gm K)).X)
    rw [SFT.rdim_constant σ S.space y (S.k.hom x), ← S.k.rdim_π]
    exact hw.dim x
  · have ua : Upper σ ℚ (A1 K) 0 :=
      upper_iff.mpr fun i hi => Betti.cohom_subsingleton_contractible hi.ne'
    have ug : Upper σ ℚ (Gm K) 1 :=
      upper_iff.mpr fun i hii => wl s _ i (fun x => by rw [(good_gm (s:=s)).dim]; exact hii)
    exact fun i hii => ua.prod ug i (by omega)

end

/-! ## PairCover -/
section
open Matrix

section
open RSys
variable {k₀ : IntermediateField ℚ ℂ} {I : Type*}
variable {P : RSys.Pred k₀ I}
  {n : Type} [DecidableEq n] [Fintype n] {X : RSys k₀ I n}

private def liftable (P : RSys.Pred k₀ I) (X : RSys k₀ I n) (m : Matrix n n ℂ) : Prop :=
  ∃ (k : Type) (_ : DecidableEq k) (_ : Fintype k) (Y : RSys k₀ I k), ∃ f g,
    P Y ∧ X.IsHom Y f ∧ Y.IsHom X g ∧ g * f = m

private lemma of_sum_one (hp : P.SumClosed)
    {ι : Type*} [Fintype ι] (m : ι → Matrix n n ℂ) (he : ∑ i, m i = 1)
    (hl : ∀ i, liftable P X (m i)) : P X := by
  have l : liftable P X 1 := by
    rw [← he]
    apply Finset.sum_induction
    · rintro _ _ ⟨_,_,_,_,_,_,hy,hf,hg,rfl⟩ ⟨_,_,_,_,_,_,hy',hf',hg',rfl⟩
      exact ⟨_,inferInstance,inferInstance,_,_,_,hp.sum hy hy',hf.fromRows hf',hg.fromCols hg',
        fromCols_mul_fromRows ..⟩
    · exact ⟨_,inferInstance,inferInstance,_,_,_,hp.unit,isHom_zero ..,isHom_zero ..,
        Matrix.zero_mul _⟩
    · exact fun i _ => hl i
  obtain ⟨_,_,_,_,f,g,hy,hf,_,e⟩ := l
  exact hp.subquot (.of_mono hf (Function.LeftInverse.injective
    (g := g.mulVec) (fun v => by rw [mulVec_mulVec,e,one_mulVec]))) hy

end

variable (s) {n : Type} [DecidableEq n] [Fintype n] [HBFinite]

lemma gsys_of_pair_general [CharZero K]
    (cover : Marked.FullCover) {P : RSys.Pred ⊤ (Gauge s)} (hp : P.SumClosed)
    (pairwise : ∀ {A B : SchFT K} [IsAffine A.X] (f : B ⟶ A)
        [IsClosedImmersion f.hom] (j : ℤ), P ((pair f).gsys s j ((pair f).finBBasis s j)))
    (Z : Cell (SchFT K)) (i : ℤ) (a : Z.BBasis s i n) :
    P (Z.gsys s i a) := by
  obtain ⟨X,f,Y,_,_,hi,_,hz,h⟩ := cover s Z i
  let b := (cone Y.incl).finBBasis s i
  apply hp.subquot (subquotient_gsys_cone s Y.incl f hi hz a b)
  apply of_sum_one hp _ (pullMat_sum_one s _ b h.sum_id)
  intro j
  let C := pair (Y.f j)
  let d := X.deg j
  let c := (C.shift d).finBBasis s i
  refine ⟨_,inferInstance,inferInstance,_,_,_,?_,isHom_gsys_pull s (h.inj j) b c,
    isHom_gsys_pull s (h.proj j) c b,?_⟩
  · refine hp.subquot (.of_mono (isHom_gsys_shift s (show d + (i-d) = i by omega) c _)
      ((LinearMap.injective_toMatrixOver_mulVec ..).mpr (LinearEquiv.injective _)))
      (pairwise (Y.f j) (i-d))
  · unfold pullMat pullB
    rw [pullS_comp, ← LinearMap.toMatrixOver_comp]

end

/-! ## All -/
section
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

variable {Y : GSys s n}

open Betti
variable [CharZero K] [HBFinite] [KunB]

section
variable [AnRegular] [Poincare] [Resolution]

private lemma dual_proper (hy : Reach Y) :
    ProperReach Y.dual := by
  obtain ⟨d,i,t,A,ha,_,_,_,a,h⟩ := hy
  have hd := ha.nonneg
  lift d to ℕ using hd
  have := ha.affine
  obtain ⟨M,hM,-⟩ := Resolution.compactifyAffine A.π ha.smooth
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let X : SNC K :=
    { bar := ⟨M.Y,M.π⟩
      Label := Fin M.n
      D := M.V
      snc := M.snc
      projective := hM
      U := A
      j := ⟨M.j,M.over⟩
      openImm := M.openImm
      range := M.range }
  refine ⟨X,d,2*d-i,d + -t,ha,?_⟩
  intro D f hf m _ _ b
  have hp : SFT.PDPair f X.j d :=
    ⟨hf,inferInstance,ha.smooth,fun x => Int.ofNat_inj.mp (ha.dim x)⟩
  refine h.dual.trans ?_
  rw [RSys.dual_tateTwist, RSys.tateTwist_add]
  exact (isomorphic_duality s hp (by omega) a b).subquotient.tateTwist τ (-t)

public theorem ReachableProper.of_hypotheses : AllReachable → ReachableProper := by
  intro all K _ _ s n _ _ Y hy
  rw [← RSys.dual_dual Y]
  exact dual_proper (all s _ _ _ Y.dual (.dual hy))

end

open TopAffine.PairVertex

private lemma pair_reach (ind : PairInduction) {A D : SchFT K}
    (f : D ⟶ A) [IsClosedImmersion f.hom] (i : ℤ) :
    Reach ((pair f).gsys s i ((pair f).finBBasis s i)) := by
  have base (V : PairVertex K) (hv : Basic s V) : Reach (V.canon s) := by
    obtain ⟨_,_,_,_⟩ := hv
    exact Reach.subquot (Reach.twist
      (Reach.single ((single V.X).finBBasis s V.n)) V.t) (V.canon_empty s _)
  have h := ind _ _ (canon_propagates s Reach Reach.subquot) base (PairVertex.of f i 0)
  rw [← RSys.tateTwist_zero ((pair f).gsys s i _) τ]
  exact h

private lemma proper_reach (ind : PairInduction) (hy : ProperReach Y) : Reach Y := by
  obtain ⟨X,_,i,t,-,h⟩ := hy
  exact Reach.subquot
    (Reach.twist (pair_reach ind (X.bar.closedImm _) i) t)
    (h _ X.j.truePair_vanishingIdeal _)

public theorem AllReachable.of_hypotheses [Resolution] [AnRegular] [Poincare] :
    PairInduction → SuspensionTransfer → SuspensionModel → WeakLefschetz.Affine →
    Marked.FullCover → AllReachable := by
  intro ind sus model wl cover K _ _ s
  have pad : Padding s := exists_padding sus model wl
  have hs : (Reach (s:=s)).SumClosed :=
    { unit := Reach.unit
      sum := fun h h' => Reach.sum pad h h'
      subquot := fun h h' => Reach.subquot h' h }
  refine RSys.Pred.generate_le ?_
    { unit := hs.unit
      sum := fun ⦃_ _⦄ _ _ _ _ ⦃_ _⦄ h h' => hs.sum h h'
      tens := fun ⦃_ _⦄ _ _ _ _ ⦃_ _⦄ h h' => Reach.tens h h'
      dual := fun ⦃_⦄ _ _ ⦃_⦄ h => proper_reach ind (dual_proper h)
      subquotient := fun ⦃_ _⦄ _ _ _ _ ⦃_ _⦄ h h' => hs.subquot h' h }
  rintro n _ _ _ ⟨X,i,b,rfl⟩
  exact gsys_of_pair_general s cover hs (fun f _ i => pair_reach ind f i) X i b

end

/-! ## Farm -/
section
open SFT Set

variable {A W : SchFT K}

private def openIso (w : W ⟶ A) [IsOpenImmersion w.hom] : W ≅ A.openSub w.hom.opensRange :=
  isoMk w.hom.isoOpensRange ((w.hom.isoOpensRange_hom_ι_assoc A.π).trans w.over)

variable (s) [CharZero K]

lemma exists_farm [Resolution] [IsAffine A.X] [PathConnectedSpace (A.pt σ)]
    (w : W ⟶ A) [IsOpenImmersion w.hom]
    {ι : Type} {D : ι → A.X.IdealSheafData} (snc : A.π.SNC D)
    (hw : ∀ x, x ∈ range w.hom ↔ ∀ i, x ∉ (D i).support)
    {r : ℕ} (dim : ∀ x, A.π.rdim x = r+1)
    (lower : 2 ≤ r) :
    ∃ F : Farm s, F.r = r ∧ Nonempty (A ≅ F.A) ∧ Nonempty (W ≅ F.X.openSub F.W) := by
  classical
  obtain ⟨M,hp,hyp,H,hH,hs⟩ := Resolution.compactifyAffineExt A.π D snc
  have := IsProjective.isProper M.π
  have : IsSFT M.π := {}
  let X : SchFT K := ⟨M.Y,M.π⟩
  let j : A ⟶ X := ⟨M.j,M.over⟩
  have : IsOpenImmersion j.hom := M.openImm
  have : IsOpenImmersion (w ≫ j).hom := by rw [comp_hom]; infer_instance
  have := snc.finite
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin (ι ⊕ Fin M.n)
  let B := Finset.univ.image (fun i => e (.inr i))
  refine ⟨{ X := X
            U := j.hom.opensRange
            W := (w ≫ j).hom.opensRange
            r := r
            n := Fintype.card (ι ⊕ Fin M.n)
            D := Sum.elim H M.V ∘ e.symm
            isB := B
            projective := hp
            snc := hs.restrict e.symm.injective
            dim := M.rdim_eq dim
            lower := lower
            memU := ?_
            memW := ?_
            hyperplane := hyp
            affine := ?_
            connected := ?_ }, rfl, ⟨openIso j⟩, ⟨openIso (w ≫ j)⟩⟩
  · intro x
    simpa [B] using M.range x
  · have pull (x : A.X) (i) : M.j x ∉ (H i).support ↔ x ∉ (D i).support := by
      rw [← hH, Scheme.IdealSheafData.support_comap]
      rfl
    intro y
    change (∃ z, M.j (w.hom z) = y) ↔ _
    rw [← e.forall_congr_right]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.forall, Sum.elim_inl,
      Sum.elim_inr]
    rw [← M.range]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨fun i => (pull _ i).mpr ((hw _).mp (mem_range_self _) i), mem_range_self _⟩
    · rintro ⟨hv,x,rfl⟩
      obtain ⟨z,rfl⟩ := (hw x).mpr fun i => (pull x i).mp (hv i)
      exact ⟨z,rfl⟩
  · exact IsAffine.of_isIso (openIso j).inv.hom
  · have surj : Function.Surjective ((openIso j).hom.an σ) := by
      intro y
      refine ⟨(openIso j).inv.an σ y, ?_⟩
      rw [← ContinuousMap.comp_apply, ← comp_an, Iso.inv_hom_id, id_an]
      rfl
    exact surj.pathConnectedSpace (ContinuousMap.continuous _)

end

/-! ## Final -/
section
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {Y : GSys s m} {Z : GSys s n} {A B : SchFT K} {d e i j t u : ℤ}

variable [HBFinite]

lemma Hit.slice (wl : WeakLefschetz.Slice) (hy : Hit Y d i t) (hi : 0 < i)
    (hd : i ≤ d) : Hit Y i i t := by
  obtain ⟨A,⟨_,_,_,ad⟩,ha⟩ := hy
  obtain ⟨B,f,_,_,_,_,bd,_,_,hf⟩ := wl s A d.toNat
    (fun x => by have := ad x; omega) (fun i : Empty => i.elim) i.toNat
    (by omega) (by omega)
  exact ⟨B,⟨‹_›,‹_›,‹_›,fun x => by rw [bd]; omega⟩,ha.mono f (hf i (by omega))⟩

private lemma slice [KunB] (wl : WeakLefschetz.Slice) (pad : Padding s)
    (hy : Hit Y d i t) (hi : 0 < i) (h₁ : t ≤ i) (h₂ : i ≤ t+t) : Hit Y i i t := by
  have hd : 0 ≤ d := by
    obtain ⟨_,ha,-⟩ := hy
    exact ha.nonneg
  exact ((hy.sum (Hit.pad_unit pad h₁ h₂) hi.ne').slice wl hi
    (by omega)).subquot (RSys.subquotient_sum_left ..)

private lemma Inside.iso (hy : Inside Y A i t) (e : A ≅ B) : Inside Y B i t := by
  obtain ⟨_,_,_,b,hb⟩ := hy
  exact ⟨_,_,_,finBBasis ..,hb.trans
    ((isomorphic_gsys_iso s ((singleFunctor _).mapIso e) b _).subquotient.tateTwist τ t)⟩

open SFT

variable [CharZero K] [KunB] [Resolution]

/-- Add two padding surfaces to furnish the farm and vanishings. -/
lemma pad_to_farm (wl : WeakLefschetz.Affine) (pad : Padding s) (hy : Hit Y i i t)
    (r : ℕ) (hr : (r : ℤ)+1 = i+2+2) (lower : 2 ≤ r) :
    ∃ F : Farm s, F.r = r ∧ F.Vanish ∧ Inside Y F.A F.d (t+1+1) := by
  obtain ⟨A,ha,hin⟩ := hy
  obtain ⟨S,W,D,j,hs,hpad,snc,_,rng,van⟩ := pad
  have range (x) : x ∈ Set.range j.hom ↔ ∀ l, x ∉ (D l).support := by
    rw [rng]
    exact ⟨fun h _ => h, fun h => h ()⟩
  have := ha.smooth
  have := ha.affine
  let E : Empty → A.X.IdealSheafData := Empty.elim
  have empty (x) : x ∈ Set.range (𝟙 A : A ⟶ A).hom ↔ ∀ l, x ∉ (E l).support :=
    ⟨fun _ l => l.elim, fun _ => ⟨_,rfl⟩⟩
  obtain ⟨_,_,_,dim⟩ := (ha.prod hs).prod hs
  have dim' (x) : _ = r+1 := (Nat.cast_injective (R := ℤ))
    ((dim x).trans (by omega))
  have : IsOpenImmersion (𝟙 A : A ⟶ A).hom := inferInstanceAs (IsOpenImmersion (𝟙 _))
  have snc0 : A.π.SNC E := Scheme.Hom.snc_empty.mpr ‹_›
  obtain ⟨F,hF,⟨e⟩,⟨w⟩⟩ := exists_farm s (prodMap (prodMap (𝟙 A) j) j)
    (prodDivisor_snc (prodDivisor_snc snc0 snc) snc)
    (prodDivisor_range (prodDivisor_range empty range) range) dim' lower
  have ua : Upper σ ℚ A i :=
    upper_iff.mpr fun k hk => wl s A k fun x => by rw [ha.dim]; exact hk
  have uw : Upper σ ℚ W 1 := fun k hk => van k (by omega)
  refine ⟨F,hF,fun k hk => upper_iff.mp (((ua.prod uw).prod uw).iso w) k (by omega),?_⟩
  rw [show (F.d : ℤ) = i+2+2 by simp [Farm.d,hF,hr]]
  exact ((hin.mul hpad).mul hpad).iso e

public theorem proveHarvest :
    WeakLefschetz.Affine → WeakLefschetz.Slice → SuspensionTransfer →
    SuspensionModel → AllReachable → Harvest := by
  intro wl sl sus model reach K _ _ s m _ _ Y hy
  have pad : Padding s := exists_padding sus model wl
  have hy' : Reach Y := reach s _ _ _ Y hy
  filter_upwards [Reach.eventual pad hy', Filter.eventually_ge_atTop 1] with a h ha
  obtain ⟨d,hit⟩ := h
  obtain ⟨F,hF,van,hin⟩ := pad_to_farm wl pad (slice sl pad hit
    (by omega) (by omega) (by omega))
    (4*a.toNat+4) (by omega) (by omega)
  have htw : Inside (Y.tateTwist (GSys.tate s) a) F.A F.d F.r := by
    rw [show (F.r : ℤ) = (3*a+2)+1+1+a by omega]
    exact hin.twist a
  refine ⟨F,_,finBBasis ..,?_,van,htw.basis _⟩
  exact ⟨2*a.toNat+2, by dsimp [Farm.d]; omega⟩

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Affine
