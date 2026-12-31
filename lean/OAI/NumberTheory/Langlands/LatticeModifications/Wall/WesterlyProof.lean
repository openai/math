module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Westerly
public import OAI.NumberTheory.Langlands.AG.UltraCharted
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Slide.Forecast

/-!
# Westerly law from seam law
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape Filter
open scoped Ultra

variable {I : Type} {Δ : UFrame I}

private lemma pair {k : Type} [Field k] {X Y : Space k} {A : CommAlgCat.{0} k}
    {x : X (Δ.up A)} {y : Y (Δ.up A)} {xs ys}
    (hx : Δ.Rep x xs) (hy : Δ.Rep y ys) :
    Δ.Rep (X := X ×ₛ Y) (x,y) (fun i => (xs i,ys i)) := by
  obtain ⟨a,rfl,hx⟩ := hx
  obtain ⟨b,rfl,hy⟩ := hy
  refine ⟨(a,b),rfl,?_⟩
  filter_upwards [hx,hy] with i hi hj using Prod.ext hi hj

section

variable {G : Ground} {A B : G.Alg} {σ : Type}

private lemma proj_map (f : A ⟶ B) (x) :
    core.proj G.p _ (G.line.map f x) = f (core.proj G.p _ x) :=
  ConcreteCategory.congr_hom (core.map_proj G.p f) x

private lemma proj_rep {x : G.line (Δ.up A)} {xs}
    (h : Δ.Rep x xs) :
    core.proj G.p _ x = Δ.cls (fun i => core.proj G.p _ (xs i)) := by
  obtain ⟨a,rfl,ha⟩ := h
  rw [proj_map, Δ.ult_apply, Δ.cls_eq]
  filter_upwards [ha] with i hi
  rw [← hi, proj_map]
  rfl

private lemma line_unique [PerfectRing (Δ.up A) G.p]
    {x y : G.line (Δ.up A)} {xs} (hx : Δ.Rep x xs) (hy : Δ.Rep y xs) :
    x = y :=
  (ConcreteCategory.bijective_of_isIso (core.proj G.p (Δ.up A))).1 ((proj_rep hx).trans (proj_rep hy).symm)

private lemma meadow_unique [PerfectRing (Δ.up A) G.p]
    {x y : G.meadow σ (Δ.up A)} {xs} (hx : Δ.Rep x xs) (hy : Δ.Rep y xs) :
    x = y := by
  funext j
  let f : G.meadow σ ⟶ G.line := ⟨fun u => u j, fun _ _ => rfl⟩
  exact line_unique (hx.app f) (hy.app f)

private lemma realize (Δ : UFrame I) [PerfectRing A G.p] (xs : I → G.meadow σ A) :
    ∃ x, Δ.Rep x xs := by
  let B := UFrame.PowAlg I A
  have : PerfectRing B G.p := by
    have b := PerfectRing.bijective_frobenius (R := A) (p := G.p)
    refine ⟨fun _ _ he => funext fun i => b.1 (congrFun he i), fun y => ?_⟩
    choose x hx using fun i => b.2 (y i)
    exact ⟨x, funext hx⟩
  choose t ht using fun j => (ConcreteCategory.bijective_of_isIso (core.proj G.p B)).2
    (fun i => core.proj G.p _ (xs i j))
  refine ⟨_,t,rfl,.of_forall fun i => funext fun j => ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (core.proj G.p A)).1
  exact (proj_map (UFrame.proj A i) (t j)).trans (congrFun (ht j) i)

end

namespace Deck

open AlgebraicGeometry.Langlands

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
  {O : Layer S} {σ : Type} {Y : Deck O σ} {W : Setting R} {r : Reading W O}
  {ct : Y.Activation r C}
  {D : CFF.FunctionField R.k} {T : Finset D.Places}
  {b : BG Y.special D T} {j : Y.Chart b} {U : Finset D.Places} {δ : ℝ}

private lemma atlas_unique {l : ℕ} {A : R.Alg} [PerfectRing (Δ.up A) R.p]
    {x y : S.atlas l (Δ.up A)} {xs} (hx : Δ.Rep x xs) (hy : Δ.Rep y xs) :
    x = y := by
  by_cases h : l = 0
  · subst l
    exact @Subsingleton.elim (S.Matrices (R.Jet 0 (Δ.up A))) _ _ _
  · have : NeZero l := ⟨h⟩
    exact S.reed_injective (meadow_unique (hx.app (S.reed l)) (hy.app (S.reed l)))

private lemma bases_unique {A : R.Alg} [PerfectRing (Δ.up A) R.p]
    {x y : Y.Bases (Δ.up A)} {xs} (hx : Δ.Rep x xs) (hy : Δ.Rep y xs) :
    x = y :=
  Prod.ext (line_unique (hx.app (prod.fst ..)) (hy.app (prod.fst ..))) <|
    Prod.ext
      (atlas_unique (hx.app (prod.snd .. ≫ prod.fst ..)) (hy.app (prod.snd .. ≫ prod.fst ..)))
      (meadow_unique (hx.app (prod.snd .. ≫ prod.snd ..)) (hy.app (prod.snd .. ≫ prod.snd ..)))

private lemma generic_mem {A : R.Alg} (x : R.line A)
    (hx : IsUnit (core.proj R.p _ x)) (p) : point x p ∈ R.generic := by
  let m : R.line.Pt → Prop := Pt.lift (fun z p => core.proj R.p _ z ∈ p.asIdeal)
    (by intros; rw [proj_map]; rfl)
  rintro ⟨q,e⟩
  have hm : m (point x p) := by
    rw [← e]
    cases q with
    | point B _ b =>
      change (core.proj R.p B).hom 0 ∈ b.asIdeal
      rw [map_zero]; exact b.asIdeal.zero_mem
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hm hx)

variable (s : j.Slide ct Δ U δ) (P : TwoStage F Δ)

private lemma parameter :
    core.proj R.p _ (Y.t.app (s.mer P)) = P.stdW ct.t := by
  apply P.gen_inj
  change P.wH _ = P.generic (P.coarsen (Δ.cls (fun _ => ct.t)))
  rw [← proj_map, ← Y.t.naturality, proj_rep ((s.mer_rep P).app Y.t),
    P.coarsen_eq, F.vIn_cls]
  exact congrArg _ (funext fun i => (s.x i).t_bar)

private lemma act_ng {p : Y.space (Δ.up F.ring)}
    {d : I → W.Stone} {f : I → C.Framed} {v : I → F.Vec σ}
    (rp : Δ.Rep p (fun i => ct.pt (d i) (f i) (v i))) :
    ∀ q, point (Y.t.app (Y.space.map (Δ.upMap F.admitBar) p)) q ∈ R.generic := by
  apply generic_mem
  rw [Y.t.naturality, proj_map, proj_rep (rp.app Y.t)]
  rw [Δ.upMap_cls]
  simp only [ct.param]
  suffices IsUnit (F.admitBar ct.t) from this.map (Δ.upStd F.osc.bar).hom
  have tn : ct.t ≠ 0 := fun h => by simpa [h] using ct.pos
  exact isUnit_iff_ne_zero.mpr (fun h => tn (Subtype.ext h))

theorem correct [UltraCharted R.k] [SeamLaw]
    {J : Y.Spar} {w : Y.Drift} (hv : Y.Valid) (loft : w.Loft ct J) :
    (w.crest ct).Correct J := by
  intro D T b j U δ I Δ s P g d f v p ev fr rp
  obtain ⟨a,A,ha,As,rA,act⟩ :=
    SeamLaw.seamed s P g f (fr.mono fun _ h => h.1)
  let M := R.meadow σ
  have wt : ∀ᶠ i in Δ.f, ∃ z : M F.ring,
      Y.Bases.map F.admitBar (Y.bases.app (ct.pt (d i) (f i) (v i))) =
        w.bases.app (a i,(s.x i).spot (s.z i),M.map F.admitBar z) := by
    filter_upwards [fr,ha] with i h k
    exact Chart.Arc.Wind.bases _ _ _ _ h.2 _ _ k.1
  obtain ⟨z,hz⟩ := wt.choice
  obtain ⟨t,rt⟩ := realize Δ z
  obtain ⟨y,co,byy⟩ := loft.bases _ P.local_stdW _ (parameter s P) A As (M.map P.vW t)
  refine Chart.Slide.arrives_of_generic g hv P ev (ha.mono fun _ h => h.2) rp co act ?_
  refine hv.bases_inj_generic (act_ng rp) ?_
  erw [Y.bases.naturality, Y.bases.naturality, byy, ← w.bases.naturality]
  refine bases_unique ((rp.app Y.bases).map F.admitBar) ?_
  refine ((pair rA (pair (s.mer_rep P) ?_)).app w.bases).congr (hz.mono fun _ h => h.symm)
  have e : P.vW ≫ P.wH = Δ.upMap F.admitBar := by
    ext x
    exact P.coarsen_eq x
  change Δ.Rep (M.map P.wH (M.map P.vW t)) _
  rw [← M.map_comp, e]
  exact rt.map _

end Deck

theorem westerlyLaw [SeamLaw] (h : ∀ R : Roster, UltraCharted R.k) : WesterlyLaw := by
  constructor
  intro R
  have := h R
  intros
  apply Deck.correct <;> assumption

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
