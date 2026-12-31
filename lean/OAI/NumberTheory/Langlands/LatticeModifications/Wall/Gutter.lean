module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flicker
public import OAI.NumberTheory.Langlands.LatticeModifications.Rain.Clear.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Watch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Rain

variable {R : Roster} {S : Shape R} {r : Reed S} {D : Setting R} {A B : R.Alg}


open Space MulOpposite

abbrev rainfloor {l : ℕ∞} (x : S.atlas ⊤ A) : S.atlas l A :=
  (S.forget le_top).app x

/-- Infrastructure: bridge, inspector existence and uniqueness. -/
class Gutters (R : Roster) : Prop where
  watch (S : Shape R) : S.Watch
  rise {S : Shape R} {A : R.Alg} {l : ℕ∞} (x : S.atlas l A) :
    ∃ y, rainfloor y = x
  cover {S : Shape R} {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ⊤ A) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      Topology.IsQuotientMap (primeMap φ) ∧ ∃ i : Inspector S B, i.x = (S.atlas ⊤).map φ x
  ratio {S : Shape R} (P : Prism R.k) {i j : Inspector S P.R}
      (e : i.x = j.x) :
    ∃ g : R.JAll, i = g • j
  bridge {S : Shape R} (P : Prism R.k) {l : ℕ}
      {x y : S.atlas ⊤ P.R}
      (e : (rainfloor x : S.atlas l _) = rainfloor y) :
    ∃ (A : R.Alg) (_ : PerfectRing A R.p) (_ : IsDomain A)
      (k : P.R ⟶ A) (f g : A ⟶ P.R) (z : S.atlas ⊤ A),
      k ≫ f = 𝟙 _ ∧ k ≫ g = 𝟙 _ ∧
      (S.atlas ⊤).map f z = x ∧ (S.atlas ⊤).map g z = y ∧
      rainfloor z = (S.atlas l).map k (rainfloor x)

namespace Scan

variable (p : Scan D r)

/-- Two tuples indexed by labels are conjugate by a single change of labels. -/
def Orbit (H : Subgroup R.JAll) {β : Type*} (u v : D.Stone → β) : Prop :=
  ∃ g : R.JAllᵐᵒᵖ, g.unop ∈ H ∧ ∀ d, u d = v (g • d)

namespace Orbit
variable {H : Subgroup R.JAll} {β : Type*} {u v w : D.Stone → β}

lemma refl (u : D.Stone → β) : Orbit H u u :=
  ⟨1, H.one_mem, fun _ => by rw [one_smul]⟩

lemma symm (h : Orbit H u v) : Orbit H v u := by
  obtain ⟨g, a, e⟩ := h
  exact ⟨g⁻¹, H.inv_mem a, fun _ => by rw [e, smul_inv_smul]⟩

lemma trans (h : Orbit H u v) (h' : Orbit H v w) : Orbit H u w := by
  obtain ⟨g, a, e⟩ := h
  obtain ⟨g', a', e'⟩ := h'
  exact ⟨g' * g, H.mul_mem a a', fun _ => by rw [e, e', mul_smul]⟩

end Orbit

lemma rainLC [PerfectRing A R.p] (i : Inspector S A) : IsLocallyConstant (p.pick i) :=
  IsLocallyConstant.iff_isOpen_fiber.mpr (p.lc i)

section

/-- Extra field constraint on inspectors, varying along a parameter space, and
cutting the relevant label conjugacy down to a subgroup. -/
structure Filtertip {l : ℕ} {W : Space R.k} (t : W ⟶ S.atlas l) (U : Subgroup R.JAll) where
  ok (P : Prism R.k) (i : Inspector S P.R) (w : W P.R) : Prop
  map {P Q : Prism R.k} {i : Inspector S P.R} {w} (h : ok P i w) (φ : P.R ⟶ Q.R) :
    ok Q (i.map φ) (W.map φ w)
  ratio {P i w} {j : R.JAll} :
    ok P i w → ok P (j • i) w → j ∈ U
  cover {A : R.Alg} [PerfectRing A R.p] (x : S.atlas ⊤ A) (w : W A) (e : rainfloor x = t.app w) :
    ∃ (B : R.Alg) (_ : PerfectRing B R.p) (φ : A ⟶ B),
      Topology.IsQuotientMap (primeMap φ) ∧ ∃ i : Inspector S B,
        i.x = (S.atlas ⊤).map φ x ∧
        ∀ (P : Prism R.k) (ψ : B ⟶ P.R), ok P (i.map ψ) (W.map ψ (W.map φ w))

variable {l : ℕ} {W : Space R.k} {t : W ⟶ S.atlas l} {H : Subgroup R.JAll}

private def airy [Gutters R] (t : W ⟶ S.atlas l) : Filtertip t ⊤ where
  ok _ _ _ := True
  map _ _ := trivial
  ratio _ _ := trivial
  cover x _ _ := by
    obtain ⟨B,u,φ,q,i,e⟩ := Gutters.cover x
    exact ⟨B,u,φ,q,i,e,fun _ _ => trivial⟩

variable [Gutters R] (h : OpenImm (diagonal r.base))

include h

omit [Gutters R] in
private lemma orbit_map {P Q : Prism R.k} (φ : P.R ⟶ Q.R)
    (u : D.Stone → r.Y P.R) (i : Inspector S P.R)
    (e : ∀ d, r.base.app (u d) = rainfloor i.x) :
    Orbit H u (p.pick i) ↔ Orbit H (fun d => r.Y.map φ (u d)) (p.pick (i.map φ)) := by
  constructor
  · rintro ⟨g, a, b⟩
    exact ⟨g, a, fun d => by dsimp only; rw [b, p.map]⟩
  · rintro ⟨g, a, b⟩
    exact ⟨g, a, fun d => Clear.reflects_beam h φ
      ((e d).trans (p.base i _).symm) (by rw [p.map]; exact b d)⟩

private lemma fullOp (F : Filtertip t H) [PerfectRing A R.p] (x : S.atlas ⊤ A)
    (w : W A) (ew : rainfloor x = t.app w) (u : D.Stone → r.Y A)
    (lc : IsLocallyConstant u) (hu : ∀ d, r.base.app (u d) = rainfloor x) :
    ∃ U : Set (PrimeSpectrum A), IsOpen U ∧
      ∀ (P : Prism R.k) (φ : A ⟶ P.R) (i : Inspector S P.R), i.x = (S.atlas ⊤).map φ x →
        F.ok P i (W.map φ w) →
        (primeMap φ P.star ∈ U ↔ Orbit H (fun d => r.Y.map φ (u d)) (p.pick i)) := by
  let U : Set (PrimeSpectrum A) :=
    {a | ∃ (P : Prism R.k) (φ : A ⟶ P.R) (i : Inspector S P.R),
      primeMap φ P.star = a ∧ i.x = (S.atlas ⊤).map φ x ∧
      F.ok P i (W.map φ w) ∧
      Orbit H (fun d => r.Y.map φ (u d)) (p.pick i)}
  have base {B : R.Alg} (φ : A ⟶ B) (i : Inspector S B)
      (hi : i.x = (S.atlas ⊤).map φ x) d :
      r.base.app (r.Y.map φ (u d)) = rainfloor i.x := by
    rw [r.base.naturality, hu, hi]
    exact ((S.forget le_top).naturality _ _).symm
  have mem (P : Prism R.k) (φ : A ⟶ P.R) (i : Inspector S P.R)
      (hi : i.x = (S.atlas ⊤).map φ x) (oi : F.ok P i (W.map φ w)) :
      primeMap φ P.star ∈ U ↔ Orbit H (fun d => r.Y.map φ (u d)) (p.pick i) := by
    refine ⟨?_, fun e => ⟨P, φ, i, rfl, hi, oi, e⟩⟩
    rintro ⟨Q, ψ, j, eq, hj,oj,b⟩
    obtain ⟨T, g, k, E, -⟩ := Q.extends_prime ψ φ _ eq
    rw [orbit_map p h g _ _ (base ψ j hj)] at b
    rw [orbit_map p h k _ _ (base φ i hi)]
    simp only [← Space.map_comp, E] at b ⊢
    obtain ⟨s,es⟩ := Gutters.ratio T (i := j.map g) (j := i.map k) (by
      rw [Inspector.map_x, Inspector.map_x, hi, hj, ← Space.map_comp, E, Space.map_comp])
    refine b.trans ⟨op s,F.ratio (F.map oi k) ?_, fun _ => by rw [es,p.shift]⟩
    rw [unop_op,← es,← Space.map_comp,← E, Space.map_comp]
    exact F.map oj g
  refine ⟨U, ?_, mem⟩
  obtain ⟨B, _, f, hf, i, hi, oi⟩ := F.cover x w ew
  apply hf.isOpen_preimage.mp
  -- near each prime choose shift; openness via tuple diagonal
  apply isOpen_iff_forall_mem_open.mpr
  intro a ha
  have localMem (P : Prism R.k) (φ : B ⟶ P.R) :
      primeMap φ P.star ∈ primeMap f ⁻¹' U ↔
        ∃ g : R.JAllᵐᵒᵖ, g.unop ∈ H ∧ ∀ d, r.Y.map φ (r.Y.map f (u d)) = r.Y.map φ (p.pick i (g • d)) := by
    change primeMap (f ≫ φ) P.star ∈ U ↔ _
    rw [mem _ _ (i.map φ) (by rw [Inspector.map_x, hi, Space.map_comp])
      (by rw [Space.map_comp]; exact oi P φ)]
    simp only [Orbit, Space.map_comp, p.map]
  obtain ⟨P, φ, rfl⟩ := Prism.of_prime a
  obtain ⟨g, m, hg⟩ := (localMem P φ).mp ha
  have lcg : IsLocallyConstant (fun d => p.pick i (g • d)) := by
    rw [← op_unop g]
    simp only [← p.shift]
    exact p.rainLC _
  obtain ⟨V, hV, E⟩ := Clear.tuple h (lc.comp (r.Y.map f)) lcg
    (fun d => (base f i hi d).trans (p.base i _).symm)
  refine ⟨V, ?_, hV, (E P φ).mpr hg⟩
  intro b hb
  obtain ⟨Q, ψ, rfl⟩ := Prism.of_prime b
  exact (localMem Q ψ).mpr ⟨g,m, (E Q ψ).mp hb⟩

/-- Along the irreducible bridge, compare each endpoint-constant pick tuple with
a common inspector at the generic point. The open agreement locus contains the endpoint. -/
lemma orbit_filtertip (F : Filtertip t H) (hl : (r.level : ℕ∞) ≤ l)
    (P : Prism R.k) (i j : Inspector S P.R) (w : W P.R)
    (ei : rainfloor i.x = t.app w) (ej : rainfloor j.x = t.app w)
    (oi : F.ok P i w) (oj : F.ok P j w) :
    Orbit H (p.pick i) (p.pick j) := by
  obtain ⟨A, _, _, k, f, g, z, ef, eg, ezf, ezg, ee⟩ := Gutters.bridge P (ei.trans ej.symm)
  have ew : rainfloor z = t.app (W.map k w) := by rw [ee,ei,t.naturality]
  have eq := congrArg (S.forget hl).app ee
  have e := congrArg (S.forget hl).app (ei.trans ej.symm)
  unfold rainfloor at eq e
  rw [Space.Hom.naturality,S.forget_forget,S.forget_forget] at eq
  rw [S.forget_forget,S.forget_forget] at e
  change (rainfloor z : S.atlas r.level _) = (S.atlas _).map k (rainfloor i.x) at eq
  obtain ⟨Q,φ,hφ,c,hc,oc⟩ :
      ∃ (Q : Prism R.k) (φ : A ⟶ Q.R), primeMap φ Q.star = ⊥ ∧
        ∃ c : Inspector S Q.R, c.x = (S.atlas ⊤).map φ z ∧ F.ok Q c (W.map φ (W.map k w)) := by
    obtain ⟨B,_,a,q,i,hi,oi⟩ := F.cover z _ ew
    obtain ⟨p,hp⟩ := q.surjective ⊥
    obtain ⟨Q,b,rfl⟩ := Prism.of_prime p
    exact ⟨Q,a ≫ b,hp,i.map b,by rw [Inspector.map_x,hi,map_comp], by rw [map_comp]; exact oi Q b⟩
  have endpoint (a : A ⟶ P.R) (b : Inspector S P.R) (ea : k ≫ a = 𝟙 _)
      (eb : (S.atlas ⊤).map a z = b.x)
      (ob : F.ok P b w)
      (hb : (rainfloor b.x : S.atlas r.level _) = rainfloor i.x) :
      Orbit H (fun d => r.Y.map (k ≫ φ) (p.pick b d)) (p.pick c) := by
    obtain ⟨U, hU, E⟩ := p.fullOp h F z _ ew (fun d => r.Y.map k (p.pick b d))
      ((p.rainLC b).comp _) (fun d => by
        rw [r.base.naturality, eq, ← hb, p.base])
    have hs := E P a b eb.symm (by rw [← map_comp,ea,Space.map_id]; exact ob)
    simp only [← Space.map_comp, ea, Space.map_id] at hs
    have : (⊥ : PrimeSpectrum A) ⤳ primeMap a P.star := by
      exact (PrimeSpectrum.le_iff_specializes _ _).mp bot_le
    simpa only [Space.map_comp] using (E Q φ c hc oc).mp
      (hφ.symm ▸ this.mem_open hU (hs.mpr (.refl _)))
  obtain ⟨w, m, hw⟩ := (endpoint f i ef ezf oi rfl).trans (endpoint g j eg ezg oj e.symm).symm
  exact ⟨w,m, fun d => Clear.reflects_beam h (k ≫ φ)
    ((p.base i d).trans (e.trans (p.base j _).symm)) (hw d)⟩

lemma orbit (P : Prism R.k) (i j : Inspector S P.R)
    (e : (rainfloor i.x : S.atlas r.level _) = rainfloor j.x) :
    Orbit ⊤ (p.pick i) (p.pick j) :=
  p.orbit_filtertip h (airy (𝟙 _)) le_rfl P i j _ rfl e.symm trivial trivial

end

end Scan

lemma gutter_watch [Gutters R] {l : ℕ∞} (P : Prism R.k) (x : S.atlas l P.R) :
    ∃ i : Inspector S P.R, rainfloor i.x = x := by
  obtain ⟨y, rfl⟩ := Gutters.rise x
  obtain ⟨i, rfl⟩ := Gutters.watch S P.K y
  exact ⟨i, rfl⟩

lemma map_rainfloor {i : Inspector S A} {l : ℕ∞} {x : S.atlas l A}
    (e : rainfloor i.x = x) (φ : A ⟶ B) :
    rainfloor (i.map φ).x = (S.atlas l).map φ x :=
  e ▸ (S.forget le_top).naturality _ _


namespace Scan

variable [Gutters R] (p : Scan D r) (h : OpenImm (diagonal r.base))

include h

/-- Through a finite-level tuple above the base, the locus where it faithfully
describes scan observations up to label shift is open. -/
lemma gutter {U : Space R.k} (q : U ⟶ S.atlas r.level)
    (σ : D.Stone → (U ⟶ r.Y)) (lc : IsLocallyConstant σ)
    (over : ∀ d, σ d ≫ r.base = q) :
    ∃ V : Set U.Pt, IsOpen V ∧ ∀ (P : Prism R.k) (x : U P.R) (i : Inspector S P.R),
      rainfloor i.x = q.app x →
      (point x P.star ∈ V ↔ Orbit ⊤ (fun d => (σ d).app x) (p.pick i)) := by
  have ba {A} (x : U A) d : r.base.app ((σ d).app x) = q.app x := by rw [← over d]; rfl
  choose w hw using fun (P : Prism R.k) (x : U P.R) => gutter_watch P (q.app x)
  have see (P : Prism R.k) (x : U P.R) (i : Inspector S P.R) (hi : rainfloor i.x = q.app x) :
      Orbit ⊤ (fun d => (σ d).app x) (p.pick (w P x)) ↔ Orbit ⊤ (fun d => (σ d).app x) (p.pick i) :=
    let b := p.orbit h P (w P x) i ((hw P x).trans hi.symm)
    ⟨(·.trans b), (·.trans b.symm)⟩
  let t : Pixel U Prop :=
    ⟨fun P x => Orbit ⊤ (fun d => (σ d).app x) (p.pick (w P x)), by
      intro P Q φ x
      apply propext
      rw [see Q _ ((w P x).map φ)
        ((map_rainfloor (hw P x) φ).trans (q.naturality _ _).symm)]
      simp only [Space.Hom.naturality]
      exact (p.orbit_map h φ _ _ fun d => (ba x d).trans (hw P x).symm).symm⟩
  refine ⟨{v | t.image v}, ?_, fun P x i hi => ?_⟩
  · apply pt_isOpen_perfect R.p
    intro A _ x
    obtain ⟨z, hz⟩ := Gutters.rise (q.app x)
    obtain ⟨U', hU, E⟩ := p.fullOp h (airy q) z x hz (fun d => (σ d).app x)
      (lc.comp (fun f => f.app x)) (fun d => (ba x d).trans hz.symm)
    suffices point x ⁻¹' {v | t.image v} = U' by rwa [this]
    ext a
    obtain ⟨P, φ, rfl⟩ := Prism.of_prime a
    obtain ⟨i, hi⟩ := Gutters.watch S P.K ((S.atlas ⊤).map φ z)
    have hlo : rainfloor i.x = q.app (U.map φ x) := by
      rw [hi, q.naturality, ← hz]; exact (S.forget le_top).naturality _ _
    change t.sample _ _ ↔ _
    rw [t.sample_prime, E P φ i hi trivial]
    exact (see P _ i hlo).trans (by simp only [Space.Hom.naturality])
  · change t.image _ ↔ _
    rw [t.image_point]
    exact see P x i hi

end Scan
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
