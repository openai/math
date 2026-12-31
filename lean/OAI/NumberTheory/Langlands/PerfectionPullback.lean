module

public import OAI.NumberTheory.Langlands.AG.Equiv
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Perfections and pullbacks -/

public section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Langlands
open Space
variable {k : Type} [CommRing k] {p : ℕ}
variable {P X Y Z : Space k} {a : P ⟶ X} {b : P ⟶ Y} {c : X ⟶ Z} {d : Y ⟶ Z}

lemma PerfectEquiv.base (hc : PerfectEquiv p c)
    (h : IsPullback a b c d) : PerfectEquiv p b := by
  intro A _
  constructor
  · intro x y e
    exact h.app_ext ((hc A).injective (by rw [h.w_app, h.w_app, e])) e
  · intro y
    obtain ⟨x, e⟩ := (hc A).surjective (d.app y)
    obtain ⟨z, -, hy⟩ := h.exists_app x y e
    exact ⟨z, hy⟩

private lemma pb_twist (h : IsPullback a b c d) (σ : k →+* k) :
    IsPullback (a.baseChange σ) (b.baseChange σ) (c.baseChange σ) (d.baseChange σ) :=
  isPullback_of_app (congrArg (Hom.baseChange σ) h.w)
    (fun _ _ _ ↦ h.app_ext) (fun _ ↦ h.exists_app)

variable (p) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.rootStage (h : IsPullback a b c d) (n : ℕ) :
    IsPullback (a.rootStage p n) (b.rootStage p n) (c.rootStage p n) (d.rootStage p n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact pb_twist ih _

lemma Space.rootStep_naturality {A : CommAlgCat.{0} k}
    (f : X ⟶ Y) (n : ℕ) (x : X.rootStage p (n+1) A) :
    (f.rootStage p n).app ((X.rootStep p n).app x) =
      (Y.rootStep p n).app ((f.rootStage p (n+1)).app x) :=
  (f.rootStage p n).naturality (rootProj p A) x

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.perfection (h : IsPullback a b c d) :
    IsPullback (a.perfection p) (b.perfection p) (c.perfection p) (d.perfection p) := by
  apply isPullback_of_app
  · rw [← Hom.perfection_comp, ← Hom.perfection_comp, h.w]
  · intro A x y hx hy
    exact RootSeq.ext (funext fun n ↦ (h.rootStage p n).app_ext
      (congrArg (fun t ↦ t.val n) hx) (congrArg (fun t ↦ t.val n) hy))
  · intro A x y e
    choose z hx hy using fun n ↦ (h.rootStage p n).exists_app (x.val n) (y.val n)
      (congrArg (fun t ↦ t.val n) e)
    refine ⟨⟨z, ?_⟩, RootSeq.ext (funext hx), RootSeq.ext (funext hy)⟩
    intro n
    apply (h.rootStage p n).app_ext
    · rw [rootStep_naturality, hx, hx, x.step]
    · rw [rootStep_naturality, hy, hy, y.step]

namespace Space.perfection
variable {p} {f : X ⟶ Y}

lemma cartesian
    (h : IsPullback (f.baseChange (rootTwist p)) (X.rootProjHom p) (Y.rootProjHom p) f) :
    IsPullback (f.perfection p) (proj p X) (proj p Y) f := by
  have hn (n : ℕ) : IsPullback (f.rootStage p (n+1))
      (X.rootStep p n) (Y.rootStep p n) (f.rootStage p n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact pb_twist ih (rootTwist p)
  refine isPullback_of_app rfl ?_ ?_
  · intro A x y hx hy
    refine RootSeq.ext (funext fun n ↦ ?_)
    induction n with
    | zero => exact hy
    | succ n ih =>
      exact (hn n).app_ext (congrArg (fun t ↦ t.val (n+1)) hx)
        (by rw [x.step, y.step, ih])
  · intro A y x e
    let T n := {z : X.rootStage p n A // (f.rootStage p n).app z = y.val n}
    have ht (n) (z : T n) : ∃ z' : T (n+1), (X.rootStep p n).app z'.1 = z.1 := by
      obtain ⟨w, hw, hw'⟩ := (hn n).exists_app (y.val (n+1)) z.1
        ((y.step n).trans z.2.symm)
      exact ⟨⟨w, hw⟩, hw'⟩
    choose s hs using ht
    let z : (n : ℕ) → T n := Nat.rec ⟨x, e.symm⟩ s
    exact ⟨⟨fun n ↦ (z n).1, fun n ↦ hs n (z n)⟩,
      RootSeq.ext (funext fun n ↦ (z n).2), rfl⟩

end Space.perfection

lemma primeMap_rootProj (A : CommAlgCat.{0} k) (x : PrimeSpectrum A) :
    primeMap (rootProj p A) x = x := by
  ext a
  exact x.isPrime.pow_mem_iff_mem p (Fact.out : p.Prime).pos

variable {f : X ⟶ Y}

lemma OpenImm.rootProj (hf : OpenImm f) :
    IsPullback (f.baseChange (rootTwist p)) (X.rootProjHom p) (Y.rootProjHom p) f := by
  have := hf.mono
  apply isPullback_of_app
  · exact hom_ext fun _ _ ↦ (f.naturality _ _).symm
  · exact fun _ _ _ h _ ↦ app_injective f h
  intro A y x e
  change Y.map _ y = f.app x at e
  have hy (x₀ : PrimeSpectrum A) :
      point (X := Y) y x₀ ∈ Set.range (ptMap f) := by
    refine ⟨point x x₀, ?_⟩
    erw [ptMap_point, ← e, point_map, primeMap_rootProj]
  obtain ⟨z, hz⟩ := hf.exists_lift_point (A := rootAlg p A) y hy
  refine ⟨z, hz, app_injective f ?_⟩
  exact (f.naturality _ _).trans ((congrArg _ hz).trans e)

lemma OpenImm.cartesian (hf : OpenImm f) :
    IsPullback (f.perfection p) (perfection.proj p X) (perfection.proj p Y) f :=
  Space.perfection.cartesian (hf.rootProj p)

lemma OpenImm.perfection (hf : OpenImm f) :
    OpenImm (f.perfection p) :=
  hf.base (hf.cartesian p).flip

lemma OpenImm.isPerfect (hf : OpenImm f) [IsPerfect p Y] : IsPerfect p X := by
  let h := hf.rootProj p
  have : IsIso (X.rootProjHom p) := h.isIso_snd_of_isIso
  exact ⟨(Space.isIso_iff_bijective _).mp this⟩

lemma isPerfect_spec (A : CommAlgCat.{0} k) :
    IsPerfect p (Spec A) ↔ PerfectRing A p := by
  refine ⟨fun h ↦ ?_, fun h ↦ inferInstance⟩
  obtain ⟨φ, e⟩ := (h.bijective A).surjective (𝟙 A)
  change A ⟶ rootAlg p A at φ
  have ht (x : A) : (show A from φ x)^p = x :=
    ConcreteCategory.congr_hom (show φ ≫ rootProj p A = 𝟙 A from e) x
  refine ⟨Function.bijective_iff_has_inverse.mpr ⟨φ, fun x ↦ ?_, ht⟩⟩
  exact (map_pow φ.hom _ _).trans (ht x)

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.isPerfect (h : IsPullback a b c d)
    [IsPerfect p X] [IsPerfect p Y] [IsPerfect p Z] : IsPerfect p P := by
  constructor
  intro A
  have e (T : Space k) [IsPerfect p T] : Function.Bijective (T.map (rootProj p A)) :=
    IsPerfect.bijective A
  constructor
  · intro x y hxy
    apply h.app_ext
    · apply (e X).injective
      rw [← a.naturality, ← a.naturality, hxy]
    · apply (e Y).injective
      rw [← b.naturality, ← b.naturality, hxy]
  · intro x
    obtain ⟨u, hu⟩ := (e X).surjective (a.app x)
    obtain ⟨v, hv⟩ := (e Y).surjective (b.app x)
    have eq : c.app u = d.app v := by
      apply (e Z).injective
      rw [← c.naturality, ← d.naturality, hu, hv, h.w_app]
    obtain ⟨y, rfl, rfl⟩ := h.exists_app u v eq
    exact ⟨y, h.app_ext (by rw [a.naturality, hu]) (by rw [b.naturality, hv])⟩

lemma _root_.OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.perfectLocal (h : IsPullback a b c d)
    [PerfectLocal p X] [PerfectLocal p Y] [PerfectLocal p Z] : PerfectLocal p P := by
  have e (T : Space k) [PerfectLocal p T] : ZarEquiv (T.coreProj p) :=
    PerfectLocal.zarEquiv
  constructor
  constructor
  · intro A x y eq
    erw [coreProj_app, coreProj_app] at eq
    have h₁ := (e X).inj (x := a.app x) (y := a.app y) (by
      erw [coreProj_app, coreProj_app, ← a.naturality, ← a.naturality, eq])
    have h₂ := (e Y).inj (x := b.app x) (y := b.app y) (by
      erw [coreProj_app, coreProj_app, ← b.naturality, ← b.naturality, eq])
    refine (ZLocal.and h₁ h₂).mono fun φ ⟨ha,hb⟩ ↦ ?_
    change P.map _ _ = P.map _ _
    exact h.app_ext (by erw [a.naturality, a.naturality]; exact ha)
      (by erw [b.naturality, b.naturality]; exact hb)
  · intro A x
    refine (ZLocal.and ((e X).surj (a.app x)) ((e Y).surj (b.app x))).bind ?_
    rintro B φ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    erw [coreProj_app, ← a.naturality] at hu
    erw [coreProj_app, ← b.naturality] at hv
    have hg := (e Z).inj (x := c.app u) (y := d.app v) (by
      erw [coreProj_app, coreProj_app, ← c.naturality, ← d.naturality, hu, hv, h.w_app])
    refine ZLocal.mono hg fun ψ g ↦ ?_
    change Z.map (core.map p ψ) _ = Z.map _ _ at g
    erw [← c.naturality, ← d.naturality] at g
    obtain ⟨z, h₁, h₂⟩ := h.exists_app _ _ g
    refine ⟨z, ?_⟩
    rw [coreProj_app, P.map_comp]
    apply h.app_ext
    · erw [a.naturality, h₁, ← X.map_comp, core.map_proj, X.map_comp, hu, ← a.naturality]
    · erw [b.naturality, h₂, ← Y.map_comp, core.map_proj, Y.map_comp, hv, ← b.naturality]

end OAI.NumberTheory.Langlands.AG
