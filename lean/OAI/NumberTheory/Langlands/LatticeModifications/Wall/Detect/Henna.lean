module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect.Peep
public import OAI.NumberTheory.Langlands.AG.Action
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open CategoryTheory AG Rain

variable {R : Roster} {S : Shape R}

namespace Detect
open Space Shape MulOpposite Topology

variable {A B : R.Alg} {l : ℕ} {Z : Space R.k} {f : Z ⟶ S.atlas l}
  {P : (S.gd l).Action f} {U : Subgroup R.JAll}
  (e : Detect P U)

/-- Jointly locally constant rule on branch and label (on the support),
invariant under actors and under ambiguity in witnessing a mark. -/
structure Henna (P : (S.gd l).Action f) (U : Subgroup R.JAll)
    (D : Setting R) (α : Type) where
  stain : Z.Pt → D.Stone → α
  lc : IsLocallyConstant (Function.uncurry stain)
  invariant t j : j ∈ U → ∀ d, stain t (op j • d) = stain t d
  act {A : R.Alg} (a : (S.gd l).arr A) (z : Z A) p (h) :
    stain (point (P.act a z h) p) = stain (point z p)



/-- Local detection structure only involving existence up to shifts (possible
shifts denoted Chance), also useful with partial markings. -/
structure Gust (P : (S.gd l).Action f) (U : Subgroup R.JAll) where
  Chance {A : R.Alg} : Inspector S A → Z A → PrimeSpectrum A → R.JAll → Prop
  change {A : R.Alg} {x : Inspector S A} {z p j k} :
    Chance x z p j → Chance x z p k → k*j⁻¹ ∈ U
  pull {A B : R.Alg} {φ : A ⟶ B} {x z q j} :
    Chance (Inspector.map φ x) (Z.map φ z) q j → Chance x z (primeMap φ q) j
  smul {A : R.Alg} {x : Inspector S A} {z p j} (h : Chance x z p j) (k : R.JAll) :
    Chance (k • x) z p (j*k⁻¹)
  act {A : R.Alg} {x : Inspector S A} {z p j} (h : Chance x z p j)
    {a : S.Actor ⊤ A} (ha : a.Fits 0) (v : (S.gd l).arr A)
    (hv : v.actor = Actor.lower le_top a) (g) :
    Chance (ha.actInspector x) (P.act v z g) p j
  chance_cover {A : R.Alg} {x : Inspector S A} {z}
    (g : (S.forget le_top).app x.x = f.app z) :
    ∃ (B : R.Alg) (φ : A ⟶ B) (J : PrimeSpectrum B → R.JAll),
      IsQuotientMap (primeMap φ) ∧ Continuous J ∧ ∀ q, Chance x z (primeMap φ q) (J q)

def gust [Flicker R] : Gust P U :=
  ⟨e.Chance, Chance.change, Chance.pull, Chance.smul, fun h => h.act, e.chance_cover⟩

namespace Gust
variable (w : Gust P U)
variable {D : Setting R} {α : Type} (c : Henna P U D α)
  {x : Inspector S A} {z : Z A}

lemma chance (g : (S.forget le_top).app x.x = f.app z) (p) :
    ∃ j, w.Chance x z p j := by
  obtain ⟨_,_,_,h,_,k⟩ := w.chance_cover g
  obtain ⟨q,rfl⟩ := h.surjective p
  exact ⟨_, k q⟩

def col (x : Inspector S A) (z : Z A) (h : (S.forget le_top).app x.x = f.app z)
    (p : PrimeSpectrum A) (d : D.Stone) : α :=
  c.stain (point z p) (op (w.chance h p).choose⁻¹ • d)

lemma col_eq (h) {p j} (hj : w.Chance x z p j) (d) :
    w.col c x z h p d = c.stain (point z p) (op j⁻¹ • d) := by
  let k := (w.chance h p).choose
  have hk : w.Chance x z p k := (w.chance h p).choose_spec
  rw [← c.invariant _ _ (w.change hk hj), ←mul_smul, ← op_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  rfl

lemma col_map (φ : A ⟶ B) (h h') (q d) :
    w.col c (x.map φ) (Z.map φ z) h' q d = w.col c x z h (primeMap φ q) d := by
  obtain ⟨j,hj⟩ := w.chance h' q
  rw [w.col_eq _ _ hj, point_map, w.col_eq _ _ (w.pull hj)]

lemma col_shift (k : R.JAll) (h h') (p d) :
    w.col c (k • x) z h' p d = w.col c x z h p (op k • d) := by
  obtain ⟨_,hj⟩ := w.chance h p
  rw [w.col_eq _ _ (w.smul hj k), w.col_eq _ _ hj,mul_inv_rev, inv_inv, op_mul, mul_smul]

lemma col_act {a : S.Actor ⊤ A} (ha : a.Fits 0)
    (v : (S.gd l).arr A) (hv : v.actor = Actor.lower le_top a) (g h h') (p d) :
    w.col c (ha.actInspector x) (P.act v z g) h' p d = w.col c x z h p d := by
  obtain ⟨j,hj⟩ := w.chance h p
  rw [w.col_eq _ _ (w.act hj ha v hv g), c.act, w.col_eq _ _ hj]

lemma col_lc (h : (S.forget le_top).app x.x = f.app z) (d₀) :
    IsLocallyConstant (fun p => w.col c x z h p d₀) ∧
    ∀ᶠ d in 𝓝 d₀, ∀ p, w.col c x z h p d = w.col c x z h p d₀ := by
  obtain ⟨B,φ,J,qφ,cJ,H⟩ := w.chance_cover h
  let w' : PrimeSpectrum B × D.Stone → α := fun t => w.col c x z h (primeMap φ t.1) t.2
  have hw : IsLocallyConstant w' := by
    simp_rw [w', w.col_eq _ _ (H _)]
    exact c.lc.comp_continuous (((continuous_point _).comp
      ((continuous_primeMap φ).comp continuous_fst)).prodMk
      ((continuous_op.comp ((cJ.comp continuous_fst).inv)).smul continuous_snd))
  constructor
  · have h₀ := hw.comp_continuous (continuous_id.prodMk (continuous_const (y := d₀)))
    exact fun s => qφ.isOpen_preimage.mp (h₀ s)
  · have h₀ := hw.comp_continuous
      ((continuous_fst (Y := D.Stone)).prodMk (continuous_const (y := d₀)))
    have he := isClosedMap_snd_of_compactSpace.eventually_nhds_fiber
      (p := fun t => w' t = w' (t.1,d₀)) d₀ (by
        rintro ⟨p,d⟩ (hd : d = d₀)
        subst d
        exact (hw.eventually_eq _).mp ((h₀.eventually_eq _).mono fun _ hd h => h.trans hd.symm))
    refine he.mono fun d hd p => ?_
    obtain ⟨q,rfl⟩ := qφ.surjective p
    exact hd (q,d) rfl

lemma col_congr {x' : Inspector S A} {z' : Z A} (ex : x = x') (ez : z = z') {h h'} :
    w.col c x z h = w.col c x' z' h' := by cases ex; cases ez; rfl

def tint (x : Inspector S A) (d : D.Stone) : Coloring f α A where
  base := (S.forget le_top).app x.x
  color φ z h p := w.col c (x.map φ) z (by rwa [Inspector.map_x,Space.Hom.naturality]) p d
  lc φ z h := (w.col_lc c (x := x.map φ) (z := z)
    (by rwa [Inspector.map_x,Space.Hom.naturality]) d).1
  naturality φ ψ z h p := by
    rw [← w.col_map]
    exact congrFun (congrFun (w.col_congr _ (x.map_comp φ ψ).symm rfl) _) _
    rw [Inspector.map_x,Inspector.map_x,Space.Hom.naturality,
      Space.Hom.naturality,h,Space.Hom.naturality]

lemma tint_map (φ : A ⟶ B) (x : Inspector S A) (d) :
    (w.tint c x d).map φ = w.tint c (x.map φ) d := by
  apply Coloring.ext
  · simp only [tint,Coloring.map,Inspector.map_x, Space.Hom.naturality]
  · intro _ ψ _ _ _ _
    dsimp only [tint,Coloring.map]
    apply congrFun; apply congrFun
    apply w.col_congr _ (x.map_comp φ ψ) rfl

lemma tint_smul (j : R.JAll) (x : Inspector S A) (d) :
    w.tint c (j • x) d = w.tint c x (op j • d) := by
  refine Coloring.ext rfl ?_
  intro _ _ _ _ _ _
  simp only [tint, Inspector.map_smul]
  apply w.col_shift

lemma tint_base (x : Inspector S A) (d) :
    (w.tint c x d).base = (S.forget le_top).app x.x := rfl

lemma tint_act {a : S.Actor ⊤ A} (ha : a.Fits 0) (x : Inspector S A) (d)
    (v : (S.gd l).arr A) (hv : v.actor = Actor.lower le_top a) (g) :
    Coloring.act P v (w.tint c x d) g = w.tint c (ha.actInspector x) d := by
  refine Coloring.act_eq _ _ _ _ _ ?_ ?_
  · have ev : v = ⟨(S.forget le_top).app x.x,_,ha.lower le_top⟩ :=
      Reframe.Arrow.ext g hv
    subst v
    exact ha.forget_act le_top x.x
  · intro B φ z hz _ _
    funext p
    simp only [tint, map_actI]
    symm
    apply w.col_act c (ha.map_zero φ)
    change Actor.map φ v.actor = _
    rw [hv,Actor.lower_map]

lemma tint_color (x : Inspector S A) (d) (φ : A ⟶ B) (z) (h) (p) :
    (w.tint c x d).color φ z h p = w.col c (x.map φ) z
      (by rw [Inspector.map_x,Space.Hom.naturality,←h,w.tint_base]) p d := rfl

end Gust

variable {D : Setting R} {α : Type} (c : Henna P U D α)
  {x : Inspector S A} {z : Z A}
variable [Flicker R]

lemma tint_match [PerfectRing A R.p] (b : Badge S A) (z) (hz : e.rel b z)
    (d h p) :
    (e.gust.tint c b.inspector d).color (𝟙 A) z h p = c.stain (point z p) d := by
  have v : e.Seen (b.inspector.map (𝟙 A)) z 1 := ⟨b,by simp,hz⟩
  rw [e.gust.tint_color,e.gust.col_eq _ _ (v.chance p),inv_one,op_one,one_smul]

end Detect
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
