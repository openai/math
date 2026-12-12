module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJEtTarget
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSol
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJBaseChange
import OAI.NumberTheory.Transcendence.MumfordTate.H.AJCycleLemmas

/-!
# Étale Abel–Jacobi: construction

For smooth X; inputs: Betti cycles, Artin comparison, transport of
supported classes, continuity. The cylinder argument is used here for
descent to Chow. Also prove independence-of-model results.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Function

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Cell

attribute [local implicit_reducible] Et geometricEt Nat.Primes

section

variable {S R M N P M' N' P' : Type*}
  [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  [Module R M] [Module R N] [Module R P] [Module R M'] [Module R N'] [Module R P']
  [Module S M'] [Module S N'] [Module S P']
  [IsScalarTower R S M'] [IsScalarTower R S N'] [IsScalarTower R S P']
  {u : M →ₗ[R] M'} {v : N →ₗ[R] N'} {w : P →ₗ[R] P'}
  (hu : IsBaseChange S u) (hv : IsBaseChange S v) (hw : IsBaseChange S w)
  {f : M →ₗ[R] N} {g : N →ₗ[R] P} {f' : M' →ₗ[S] N'} {g' : N' →ₗ[S] P'}
  (hf : ∀ x, v (f x) = f' (u x)) (hg : ∀ x, w (g x) = g' (v x))

include hu hv hf

private lemma square (x) : hv.equiv (f.baseChange S x) = f' (hu.equiv x) := by
  induction x with
  | tmul => simp [hf]
  | add _ _ h₁ h₂ => simp [h₁,h₂]

variable [Module.Flat R S]

private lemma square_inj (hi : Injective f) : Injective f' := by
  intro x y h
  obtain ⟨x,rfl⟩ := hu.equiv.surjective x
  obtain ⟨y,rfl⟩ := hu.equiv.surjective y
  rw [← square hu hv hf, ← square hu hv hf] at h
  rw [baseChange_injective S f hi (hv.equiv.injective h)]

include hw hg

private lemma square_exact (he : Exact f g) : Exact f' g' := by
  have e : Exact (f.baseChange S) (g.baseChange S) := Module.Flat.lTensor_exact S he
  intro y
  obtain ⟨y,rfl⟩ := hv.equiv.surjective y
  rw [← square hv hw hg, EmbeddingLike.map_eq_zero_iff, e y,
    Set.mem_range, Set.mem_range, hu.equiv.surjective.exists]
  simp [← square hu hv hf]

end

class EtTransportLaw : Prop where
  move {k : Type} [Field k] [NumberField k] {X : SchFT k} [Smooth X.π]
    {a : ℕ} {c : X.Cycles a} {Z} (hc : Support c Z)
    (p : Nat.Primes) {s t} {σ} (h : Over s t σ) :
    etTransport _ a p _ h (etSupported s p c Z) = etSupported t p c Z

class EtGoodLaw : Prop where
  good {k : Type} [Field k] [NumberField k]
    (X : SchFT k) (a : ℕ) (s : k →+* ℂ) (p : Nat.Primes) :
    (Et X a s p).Good

variable {k : Type} [Field k] [NumberField k]
  {X : SchFT k} {a : ℕ} {Z Z' : Closeds X.X}
  {s t : k →+* ℂ} {p : Nat.Primes}

variable [ArtinKit]

section

variable (s p) {A B : Cell (SchFT k)}

private lemma compare_delta {i j : ℤ} (f : A ⟶ B) (e : i + 1 = j) (x) :
    (cone f).geomBETZ (landsQ s) p j (δB (Sp.pt s) ℤ f e x) =
      geomETZδ (emb s) p f e (A.geomBETZ (landsQ s) p i x) := by
  let e' : 1 + i = j := (add_comm 1 i).trans e
  obtain ⟨x,rfl⟩ := (A.shiftB (Sp.pt s) ℤ e').surjective x
  rw [geomBETZ_shiftB, geomETZδ_shift]
  rw [δB, δS_eq, LinearEquiv.symm_apply_apply, map_neg]
  exact congrArg Neg.neg (geomBETZ_pullB (landsQ s) p j (πCone f) x)

private lemma exact_geom {i j : ℤ} (f : A ⟶ B) (e : i + 1 = j) :
    Exact (geomETZpull (emb s) p i f) (geomETZδ (emb s) p f e) :=
  square_exact (B.isBaseChange_geomBETZ (landsQ s) p i)
    (A.isBaseChange_geomBETZ (landsQ s) p i)
    ((cone f).isBaseChange_geomBETZ (landsQ s) p j)
    (geomBETZ_pullB (landsQ s) p i f) (compare_delta s p f e)
    (exact_pullS_δS _ _ f e)

private lemma injective_pull (i : ℤ) (f : A ⟶ B) (hf : Injective (pullB (Sp.pt s) ℤ i f)) :
    Injective (geomETZpull (emb s) p i f) :=
  square_inj (B.isBaseChange_geomBETZ (landsQ s) p i)
    (A.isBaseChange_geomBETZ (landsQ s) p i)
    (geomBETZ_pullB (landsQ s) p i f) hf

end

variable {c d : X.Cycles a}

lemma BettiLift.etLift {u} (hu : BettiLift s c Z u) (p : Nat.Primes) :
    EtLift s p c Z ((single (X.complSub Z)).geomBETZ (landsQ s) p (degree a) u) :=
  (compare_delta s p _ _ u).symm.trans (congrArg _ hu)

variable [CycleBettiKit] [Smooth X.π]

section Rel

private abbrev Sol (X : SchFT k) (a : ℕ) (s : k →+* ℂ) (p : Nat.Primes) (Z : Closeds X.X) :=
  (Et X a s p).Sol (Et (X.complSub Z) a s p) (restrictEt X a s p Z)

private lemma restrict_inj (hz : X.CodimGE a Z) :
    Injective (restrictEt X a s p Z) :=
  injective_pull s p _ _ (pullB_inj hz s ℤ)

omit [CycleBettiKit] [ArtinKit] [Smooth X.π] in
private lemma comm (g : Γ s) (x) :
    restrictEt X a s p Z ((Et X a s p).ρ g x) =
      (Et (X.complSub Z) a s p).ρ g (restrictEt X a s p Z x) :=
  (etTransport_pull a p _ _ (.of g) x).symm

variable {y z : (Et X a s p).H1}

private lemma sol_unique (hz : X.CodimGE a Z) {u v}
    (hu : EtLift s p c Z u) (hv : EtLift s p c Z v)
    (hy : Sol X a s p Z u y) (hz' : Sol X a s p Z v z) :
    y = z := by
  have e := (exact_geom s p (inclOpen X Z) (next_degree a) (u-v)).mp (by
    rw [map_sub, sub_eq_zero]
    exact Eq.trans hu (Eq.symm hv))
  exact sub_eq_zero.mp ((hy.sub hz').vanish (restrict_inj hz) comm e)

private lemma sol_exists [EtTransportLaw] [EtGoodLaw] (hc : Support c Z)
    {u} (hu : EtLift s p c Z u) :
    ∃ y, Sol X a s p Z u y := by
  refine EtSpace.sol_exists (EtGoodLaw.good ..) (EtGoodLaw.good ..)
    (restrict_inj hc.ge) comm u fun g => ?_
  apply (exact_geom s p (inclOpen X Z) (next_degree a) _).mp
  rw [map_sub, sub_eq_zero]
  change geomETZδ _ _ _ _ (etTransport _ a _ _ (.of g) u) = _
  rw [← etTransport_δ, show geomETZδ _ _ _ _ u = _ from hu,
    EtTransportLaw.move hc]

/-- Solutions via Betti lifts. -/
private def At (c : X.Cycles a) (Z : Closeds X.X) (y : (Et X a s p).H1) : Prop :=
  ∃ u, BettiLift s c Z u ∧ Sol X a s p Z ((single _).geomBETZ (landsQ s) p _ u) y

private def Rel (c : X.Cycles a) (y : (Et X a s p).H1) : Prop :=
  ∃ Z, Support c Z ∧ At c Z y

private lemma At.mono (h : At c Z y) (hc : Support c Z)
    (e : Z ≤ Z') (hc' : Support c Z') :
    At c Z' y := by
  obtain ⟨u,hu,t⟩ := h
  refine ⟨_, hu.mono hc e hc', ?_⟩
  rw [geomBETZ_pullB]
  refine t.pull _ (fun g x => ?_) _ (fun x => ?_)
  · exact (etTransport_pull a p _ _ (.of g) x).symm
  · rw [restrictEt, restrictEt, ← LinearMap.comp_apply, ← geomETZpull_comp, open_enlarge]

private lemma Rel.sub (h : Rel c y) (h' : Rel d z) : Rel (c-d) (y-z) := by
  obtain ⟨Z,hc,r⟩ := h
  obtain ⟨Z',hd,r'⟩ := h'
  obtain ⟨U,hc',hd',e,e'⟩ := hc.common hd
  obtain ⟨u,hu,t⟩ := r.mono hc e hc'
  obtain ⟨v,hv,w⟩ := r'.mono hd e' hd'
  refine ⟨U,hc'.sub hd',u-v,hu.sub hc'.ge hv,?_⟩
  rw [map_sub]
  exact t.sub w

private lemma Rel.unique (h : Rel c y) (h' : Rel c z) : y = z := by
  obtain ⟨Z,hc,r⟩ := h
  obtain ⟨Z',hd,r'⟩ := h'
  obtain ⟨U,hc',_,e,e'⟩ := hc.common hd
  obtain ⟨u,hu,t⟩ := r.mono hc e hc'
  obtain ⟨v,hv,w⟩ := r'.mono hd e' hc'
  exact sol_unique hc'.ge (hu.etLift p) (hv.etLift p) t w

end Rel

variable [EtTransportLaw]

section Family

variable {A B : Cell (SchFT k)} {i : ℤ}

private def Fixed (a : ℕ) (x : A.geomETZ (emb s) p i) : Prop :=
  ∀ g : Γ s, etTransport _ a _ _ (.of g) x = x

omit [ArtinKit] [CycleBettiKit] [EtTransportLaw] in
private lemma Fixed.pull (f : A ⟶ B) {x} (h : Fixed a x) :
    Fixed a (geomETZpull (emb s) p i f x) := by
  intro g
  rw [etTransport_pull, h g]

omit [ArtinKit] [CycleBettiKit] [EtTransportLaw] in
private lemma Fixed.sub {x y : A.geomETZ (emb s) p i} (h : Fixed a x) (h' : Fixed a y) :
    Fixed a (x-y) := by
  intro g
  rw [map_sub, h g, h' g]

omit [EtTransportLaw] in
/-- Difference from the Galois translate lies in the image of restriction
and maps to zero under face 1. -/
private lemma fixed_cylinder {R : Closeds X.cylinder.X} (hz : X.CodimGE a Z)
    (hr : (X.face 1).preclosed R ≤ Z)
    (u : (single (X.cylinder.complSub R)).geomETZ (emb s) p (degree a))
    (hu : Fixed a (geomETZδ _ _ (inclOpen X.cylinder R) (next_degree a) u))
    (hru : geomETZpull _ _ _ (mapOpen (X.face 1) hr) u = 0) :
    Fixed a u := by
  intro g
  rw [← sub_eq_zero]
  obtain ⟨v,hv⟩ := (exact_geom s p (inclOpen X.cylinder R) (next_degree a)
    (etTransport _ a _ _ (.of g) u - u)).mp (by
      rw [map_sub, ← etTransport_δ, hu g, sub_self])
  suffices e : v = 0 by rw [← hv, e, map_zero]
  apply injective_pull s p _ _ (pullB_face_inj X s _ 1)
  apply restrict_inj hz
  rw [map_zero, map_zero, restrictEt, ← LinearMap.comp_apply,
    ← geomETZpull_comp, ← open_square _ hr, geomETZpull_comp,
    LinearMap.comp_apply, hv, map_sub, ← etTransport_pull, hru, map_zero, sub_self]

variable (s p)

private lemma rel_family (w : X.Family a) :
    Rel (s := s) (p := p) (w.eval 0 - w.eval 1) 0 := by
  obtain ⟨Z,R,hl,hr,u,hz,hu,hru,f,g,hfg⟩ := family_lift s w
  refine ⟨Z,hz,_,hu,?_⟩
  rw [geomBETZ_pullB]
  apply EtSpace.fixed_sol
  refine Fixed.pull _ (fixed_cylinder hz.ge hr _ ?_ ?_)
  · have := smooth_cylinder X
    have h : Fixed a (etSupported s p w.cycle w.cycle.support) :=
      fun _ => EtTransportLaw.move (.canonical _) _ _
    unfold residue at hfg
    rw [← compare_delta, hfg, map_sub, geomBETZ_pullB, geomBETZ_pullB]
    exact (h.pull f).sub (h.pull g)
  · rw [← geomBETZ_pullB, hru, map_zero]

end Family

variable (s p)

private lemma rel_zero (h : X.chow a c = 0) :
    Rel (s := s) (p := p) c 0 := by
  have hz : Rel (s := s) (p := p) (0 : X.Cycles a) 0 := by
    have hx := Support.canonical (0 : X.Cycles a)
    refine ⟨_,hx,0,by rw [BettiLift, map_zero, supported_zero hx.ge],?_⟩
    rw [map_zero]
    exact EtSpace.fixed_sol (fun _ => map_zero _)
  let H : AddSubgroup (X.Cycles a) :=
    AddSubgroup.ofSub {c | Rel (s := s) (p := p) c 0} ⟨0,hz⟩ (by
      intro x hx z hz
      have := Rel.sub (s := s) (p := p) hx hz
      rw [sub_self, sub_eq_add_neg] at this
      exact this)
  have hc : c ∈ X.rationalEquiv a := (QuotientAddGroup.eq_zero_iff _).mp h
  have : X.rationalEquiv a ≤ H :=
    (AddSubgroup.closure_le _).mpr (by rintro _ ⟨w,rfl⟩; exact rel_family s p w)
  exact this hc

section
variable [EtGoodLaw]

private lemma rel_solution {x : nullCycles X a} (r : Represents x c Z) :
    ∃ u y, EtLift s p c Z u ∧ Sol X a s p Z u y ∧ Rel c y := by
  obtain ⟨_,h⟩ := r.lift s
  obtain ⟨y,hy⟩ := sol_exists r.supp (h.etLift p)
  exact ⟨_,y,h.etLift p,hy,_,r.supp,_,h,hy⟩

variable (X a) in
lemma et_law : EtLaw X a s p (etAJ X a s p) := by
  have graph := of_graph (fun (x : nullCycles X a) y =>
      ∃ c, X.chow a c = x ∧ Rel (s := s) (p := p) c y)
    (by
      rintro _ _ _ _ ⟨c,e,h⟩ ⟨d,f,r⟩
      exact ⟨_,by rw [map_sub,e,f]; rfl,h.sub r⟩)
    (by
      intro x
      obtain ⟨c,Z,r⟩ := exists_represents X a x
      obtain ⟨_,y,_,_,hy⟩ := rel_solution s p r
      exact ⟨y,c,r.chow,hy⟩)
    (by rintro y ⟨c,e,h⟩; exact h.unique (rel_zero s p e))
  obtain ⟨f,hf⟩ := graph
  apply Classical.epsilon_spec
  refine ⟨f, fun hz => restrict_inj hz, ?_, ?_⟩
  · intro x c Z r
    obtain ⟨_,h⟩ := r.lift s
    exact ⟨_,h.etLift p⟩
  · intro x c Z r u hu y
    obtain ⟨v,z,hv,hz,h⟩ := rel_solution s p r
    rw [← (hf _ _).mp ⟨c,r.chow,h⟩]
    refine ⟨fun hy => sol_unique r.supp.ge hu hv hy hz, ?_⟩
    obtain ⟨_,hy⟩ := sol_exists r.supp hu
    rintro rfl
    rwa [← sol_unique r.supp.ge hu hv hy hz]

lemma etAJ_vanish (t : k →+* ℂ) (x : nullCycles X a)
    (hx : etAJ X a s p x = 0) : etAJ X a t p x = 0 := by
  obtain ⟨c,Z,r⟩ := exists_represents X a x
  obtain ⟨u,hu⟩ := (et_law X a s p).lift r
  obtain ⟨σ,h⟩ := exists_over s t
  let b : EtSpace.Transport (Et X a s p) (Et X a t p) :=
    ⟨h.back, etTransport _ _ _ _ h, etTransport_back _ _ _ _ h, h.continuous_back⟩
  let f := etTransport (single (X.complSub Z)) a p (degree a) h
  have hu' : EtLift t p c Z (f u) := by
    unfold f
    rw [EtLift, ← etTransport_δ]
    rw [EtLift] at hu
    rw [hu, EtTransportLaw.move r.supp]
  have hv := ((et_law X a s p).eq r hu 0).mpr hx.symm
  have ht := hv.transport b (V' := Et (X.complSub Z) a t p) f
    (fun g y => etTransport_back (single (X.complSub Z)) a p (degree a) h g y)
    (restrictEt X a t p Z) (fun x => etTransport_pull _ _ _ _ h x)
  rw [map_zero] at ht
  exact (((et_law X a t p).eq r hu' _).mp ht).symm

end

/-! ### Integral nullity for cycle classes and rational consequence -/

variable {p}
open scoped TensorProduct

private lemma class_vanish (t : k →+* ℂ) (x : X.Chow a)
    (hx : cycleClass X a s x = 0) : cycleClass X a t x = 0 := by
  obtain ⟨c,rfl⟩ := X.chow_surjective a x
  have hc := Support.canonical c
  rw [cycle_classLaw X a s c _ hc] at hx
  rw [cycle_classLaw X a t c _ hc]
  obtain ⟨σ,h⟩ := exists_over s t
  apply eq_zero_of_forall_padic_tmul_zero
  intro p
  apply ((single X).isBaseChange_geomBETZ (landsQ t) p (2*a)).equiv.injective
  rw [map_zero, IsBaseChange.equiv_tmul, one_smul, geomBETZ_pullB]
  change geomETZpull _ _ _ _ (etSupported t p c c.support) = 0
  rw [← EtTransportLaw.move hc p h, ← etTransport_pull, etSupported,
    ← geomBETZ_pullB, hx, map_zero, map_zero]

variable (X a) in
lemma classClaims : ClassClaims X a s := by
  have h : (cycleClass X a s).ker = nullCycles X a :=
    le_antisymm (le_iInf fun t _ => class_vanish s t _) (iInf_le _ s)
  refine ⟨cycle_classLaw X a s, h, baseChange_injective ℚ _ (nullCycles X a).subtype_injective,
    ?_, fun _ _ _ r => r.lift s⟩
  let e := ((single X).isBaseChange_castB (Sp.pt s) (2*a) ℤ ℚ).equiv
  have : rationalClass X a s = e.toLinearMap.comp ((cycleClass X a s).baseChange ℚ) :=
    TensorProduct.AlgebraTensorModule.ext fun _ _ => by
      erw [rationalClass, LinearMap.liftBaseChange_tmul, LinearMap.comp_apply]
  erw [this, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr e.injective),
    ker_baseChange, h]

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
