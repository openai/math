module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Cuts
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Motives
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.OrderedRoots
import Mathlib.RingTheory.Valuation.LocalSubring
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision
import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
import OAI.NumberTheory.Transcendence.Shared.UnramExt

/-!
# Excision at posts

Following the excision criterion for germs in Two/DA.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory Function IsLocalRing LocalMotives Cell

variable {R : Type} [CommRing R] {p : ℕ}

namespace Post

variable (P : Post R p)
variable {D E F X : PolynomialModel R p}

abbrev send (f : E ⟶ D) : P.Pt E → P.Pt D := fun x ↦ x.comp f.algh

lemma send_monic {f : E ⟶ D} [Mono f] : Injective (P.send f) := by
  intro x y e
  -- pass to common nhd source
  let z : P.Pt (tensor E E) := P.pair x y
  let a := proj1 E E
  let b := proj2 E E
  have ea : z.comp a.algh = x := P.pair_fst ..
  have eb : z.comp b.algh = y := P.pair_snd ..
  rw [← ea,← eb] at e ⊢
  have h : z.comp (a ≫ f).algh = z.comp (b ≫ f).algh := e
  obtain ⟨_,g,w,hw,k⟩ := P.equalize z h
  have eg : g ≫ a = g ≫ b := (cancel_mono f).mp (hom_ext k)
  rw [← hw,AlgHom.comp_assoc,← comp_algh,eg]
  rfl

lemma send_open_iff {x : D.A} {f : E ⟶ D} (h : Open x f.rh) (a : P.Pt D) :
    a ∈ Set.range (P.send f) ↔ IsUnit (a x) := by
  constructor
  · rintro ⟨b,rfl⟩
    exact h.unit.map b
  · intro u
    obtain ⟨b,e⟩ := h.lift a.toRingHom u
    obtain ⟨c,-,ec⟩ := P.of_ring a b e
    exact ⟨c,ec⟩

lemma send_trim {f : E ⟶ D} (h : Trim f) : Bijective (P.send f) := by
  constructor
  · intro b c e
    ext t
    obtain ⟨x,rfl⟩ := h.surj t
    exact AlgHom.congr_fun e x
  · intro a
    obtain ⟨b,e⟩ := (h.gi (unit_loc p P.B)).surjective (P.j.comp a.toRingHom)
    have k : RingHom.ker f.rh ≤ RingHom.ker a.toRingHom := by
      intro x hx
      rw [RingHom.mem_ker] at hx ⊢
      apply P.injective
      rw [map_zero,← RingHom.comp_apply,← e,RingHom.comp_apply,hx,map_zero]
    obtain ⟨c,-,ec⟩ := P.of_ring a _ (RingHom.liftOfSurjective_comp _ h.surj ⟨_,k⟩)
    exact ⟨c,ec⟩

lemma empty (h : Null D) : IsEmpty (P.Pt D) := ⟨fun a ↦ P.nunit (unit_map a.toRingHom h)⟩

lemma cut_excises {x y} (s : Cut D x y) :
    Excises (P.send s.j) (P.send s.i) (P.send s.r) (P.send s.l) where
  comm d := congrArg (fun f ↦ P.send f d) s.sq.symm
  mono := P.cut_r_inj s
  mono' := P.cut_i_inj s
  pull b c e := by
    obtain ⟨d,dc,db⟩ := P.cut_overlap s c b e.symm
    exact ⟨d,db,dc⟩
  lifts x h := by
    obtain ⟨b,e⟩ := (P.cut_cover s x).resolve_right h
    exact ⟨b,e,fun _ e' ↦ P.cut_l_inj s (e'.trans e.symm)⟩

/-! ### Étale excision -/

lemma special_zero : (p : ResidueField P.B) = 0 := by
  rw [← map_natCast (residue P.B), residue_eq_zero_iff]
  exact P.nunit

lemma lift_etale {f : E ⟶ D} (et : f.rh.Etale) (a : P.Pt D)
    (u : E.A →+* ResidueField P.B)
    (hu : u.comp f.rh = (residue _).comp a.toRingHom) :
    ∃ b : P.Pt E, P.send f b = a ∧ (residue _).comp b.toRingHom = u := by
  let := f.rh.toAlgebra
  let := a.toRingHom.toAlgebra
  have : Algebra.Etale D.A E.A := et
  let u' : E.A →ₐ[D.A] ResidueField P.B := ⟨u,RingHom.congr_fun hu⟩
  obtain ⟨b,hb⟩ := Hensel.smooth_lift u'
  obtain ⟨c,ec,hc⟩ := P.of_ring (f := f) a b.toRingHom (RingHom.ext b.commutes)
  exact ⟨c,hc,by rw [ec]; exact RingHom.ext hb⟩

lemma uniq_etale {f : E ⟶ D} (et : f.rh.Etale) {b c : P.Pt E}
    (e : P.send f b = P.send f c)
    (h : (residue _).comp b.toRingHom = (residue _).comp c.toRingHom) : b = c := by
  let := f.rh.toAlgebra
  let := (P.send f c).toRingHom.toAlgebra
  have : Algebra.Etale D.A E.A := et
  let b' : E.A →ₐ[D.A] P.B := ⟨b.toRingHom,AlgHom.congr_fun e⟩
  let c' : E.A →ₐ[D.A] P.B := ⟨c.toRingHom,fun _ ↦ rfl⟩
  have : b' = c' := Algebra.FormallyUnramified.ext_of_residue (RingHom.congr_fun h)
  have v := AlgHom.congr_fun this
  exact AlgHom.ext v

lemma unique_lift_etale {f : E ⟶ D} (et : f.rh.Etale) (a : P.Pt D)
    (h : ∃! u : E.A →+* ResidueField P.B,
      u.comp f.rh = (residue _).comp a.toRingHom) :
    ∃! b : P.Pt E, P.send f b = a := by
  obtain ⟨u,hu,k⟩ := h
  obtain ⟨b,rfl,rfl⟩ := P.lift_etale et a u hu
  exact ⟨b,rfl,fun c e ↦ P.uniq_etale et e (k _
    (congrArg (fun a ↦ (residue _).comp a.toRingHom) e))⟩

lemma send_nis {f : E ⟶ D} (h : Nis f) : Bijective (P.send f) := by
  rw [bijective_iff_existsUnique]
  exact fun a ↦ P.unique_lift_etale h.etale a
    ((bijective_iff_existsUnique _).mp (h.iso P.special_zero) _)

/-- Étale map, isomorphism over field points in the closed set of
the special fiber outside a principal open. -/
lemma excises_etale {x : X.A} {i : D ⟶ X} {f : E ⟶ X}
    {j : F ⟶ E} {g : F ⟶ D}
    (oi : Open x i.rh) (oj : Open (f.rh x) j.rh)
    (e : g ≫ i = j ≫ f)
    (et : f.rh.Etale)
    (h : ∀ {K : Type} [Field K] [IsAlgClosed K], (p : K) = 0 →
      ∀ (a : X.A →+* K), a x = 0 → ∃! b : E.A →+* K, b.comp f.rh = a) :
    Excises (P.send g) (P.send j) (P.send i) (P.send f) := by
  have comm (d) := congrArg (fun k ↦ P.send k d) e
  have := oi.mono
  have := oj.mono
  have inj := P.send_monic (f := i)
  refine ⟨comm,inj,P.send_monic,?_,?_⟩
  · intro a b hab
    have ha : IsUnit ((P.send i a) x) := oi.unit.map a
    rw [hab] at ha
    obtain ⟨d,rfl⟩ := (P.send_open_iff oj b).mpr ha
    exact ⟨d,inj ((comm d).trans hab.symm),rfl⟩
  · intro a ha
    refine P.unique_lift_etale et a (h P.special_zero _ ((residue_eq_zero_iff _).mpr ?_))
    exact mt (P.send_open_iff oi a).mpr ha

end Post

/-! ### Splitters at posts -/

open Polynomial MixedTate.BG

section

variable {A : Type} [CommRing A] [HenselianLocalRing A]
  [IsAlgClosed (ResidueField A)]

lemma strict_factor {n : ℕ} {q : A[X]} (m : q.Monic) (d : q.natDegree = n)
    (s : q.Separable) : ∃ x : Fin n → A, q = linear x := by
  induction n generalizing q with
  | zero =>
      exact ⟨Fin.elim0, by simp [m.natDegree_eq_zero.mp d,linear]⟩
  | succ n ih =>
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_root (q.map (residue A))
        (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [m.natDegree_map,d]; omega)))
      replace hx : aeval x q = 0 := by
        rw [aeval_def,← eval_map]; exact hx
      have dx := s.aeval_derivative_ne_zero hx
      obtain ⟨x,rfl⟩ := residue_surjective x
      erw [aeval_algebraMap_apply,coe_aeval_eq_eval] at hx dx
      obtain ⟨y,hy,-⟩ := HenselianLocalRing.is_henselian q m x
        ((residue_eq_zero_iff _).mp hx)
        (not_not.mp (mt (residue_eq_zero_iff _).mpr dx))
      obtain ⟨r,e⟩ := dvd_iff_isRoot.mpr hy
      rw [e] at d m s ⊢
      have mr := (monic_X_sub_C y).of_mul_monic_left m
      rw [(monic_X_sub_C y).natDegree_mul mr,natDegree_X_sub_C] at d
      obtain ⟨z,rfl⟩ := ih mr (by omega) (s.of_dvd (dvd_mul_left ..))
      refine ⟨Fin.cons y z,?_⟩
      rw [linear_succ,Fin.cons_zero,
        show (Fin.cons y z : Fin (n+1) → A) ∘ Fin.succ = z from
          funext fun _ ↦ Fin.cons_succ ..]
end

namespace Post

variable (P : Post R p)

lemma of_isRoot {q : P.B[X]} (m : q.Monic)
    {x : P.eta} (h : (q.map P.j).IsRoot x) :
    ∃ y, P.j y = x := by
  rw [← P.boundary]
  let a : P.B →+* P.v := P.res.codRestrict _ fun b ↦ ⟨b,rfl⟩
  have e : (algebraMap P.v P.k).comp a = P.res := rfl
  have i : IsIntegral P.v (residue _ x) := by
    refine ⟨q.map a,m.map _,?_⟩
    rw [← eval_map,map_map,e,res,← map_map]
    exact h.map
  obtain ⟨y,ey⟩ := IsIntegrallyClosed.isIntegral_iff.mp i
  exact ey ▸ y.property

lemma factor {n : ℕ} {q : P.B[X]} (m : ofDeg q n) (s : GSep p q) :
    ∃ x : Fin n → P.B, q = linear x := by
  obtain ⟨y,ey⟩ := strict_factor (m.map P.j).monic (m.map P.j).natDegree s
  choose x hx using fun i ↦ P.of_isRoot m.monic (ey.symm ▸ linear_root y i)
  exact ⟨x, Polynomial.map_injective P.j P.injective (by
    rw [ey,linear_map,show P.j ∘ x = y from funext hx])⟩

variable {D : PolynomialModel R p} {q n} (s : Splitter D q n)

lemma send_splitter : Surjective (P.send s.f) := by
  intro a
  obtain ⟨z,hz⟩ := P.factor (s.deg.map a.toRingHom) (s.sep.map _)
  obtain ⟨b,e,-⟩ := s.orders.lift _ _ hz
  obtain ⟨c,-,ec⟩ := P.of_ring a b e
  exact ⟨c,ec⟩

end Post

lemma linear_reindex {A : Type} [CommRing A] [IsLocalRing A]
    {n : ℕ} {x y : Fin n → A}
    (hx : (linear x).Separable) (e : linear x = linear y) :
    ∃! k : Equiv.Perm (Fin n), x ∘ k = y := by
  have hy := e ▸ hx
  have ix : Injective x := fun _ _ h ↦ by
    by_contra ne
    exact (linear_diff hx ne).ne_zero (sub_eq_zero.mpr h)
  have iy : Injective y := fun _ _ h ↦ by
    by_contra ne
    exact (linear_diff hy ne).ne_zero (sub_eq_zero.mpr h)
  have find (i) : ∃ j, x j = y i := by
    have hp : ∏ j, (y i - x j) = 0 := by
      simpa [linear] using (show evalRingHom (y i) (linear x) = 0 from
        e.symm ▸ linear_root y i)
    obtain ⟨j,hj⟩ : ∃ j, ¬ IsUnit (y i - x j) := by
      by_contra! h
      exact (IsUnit.prod_iff.mpr (fun j _ ↦ h j)).ne_zero hp
    have u : IsUnit (∏ k ∈ Finset.univ.erase j, (y i - x k)) := by
      refine IsUnit.prod_iff.mpr fun k hk ↦ ?_
      by_contra nk
      have m : x k - x j ∈ maximalIdeal A := by
        rw [← sub_sub_sub_cancel_left _ _ (y i)]
        exact (maximalIdeal A).sub_mem hj nk
      exact m (linear_diff hx (Finset.mem_erase.mp hk).1)
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)] at hp
    exact ⟨j,(sub_eq_zero.mp (u.mul_left_eq_zero.mp hp)).symm⟩
  choose k hk using find
  refine ⟨Equiv.ofBijective k (Finite.injective_iff_bijective.mp ?_),funext hk,?_⟩
  · exact fun i j h ↦ iy (by rw [← hk,← hk,h])
  · intro e he; ext i : 1; exact ix ((congrFun he i).trans (hk i).symm)

lemma Post.send_perm (P : Post R p) {D : PolynomialModel R p} {q n} (s : Splitter D q n)
    {b c : P.Pt s.E} (e : P.send s.f b = P.send s.f c) :
    ∃! k, P.send (s.perm k) b = c := by
  let v := P.j.comp b.toRingHom
  let w := P.j.comp c.toRingHom
  have ev : v.comp s.f.rh = w.comp s.f.rh :=
    congrArg (fun a ↦ P.j.comp a.toRingHom) e
  have sp := s.sep.go (v.comp s.f.rh) (unit_loc ..)
  rw [s.orders.split_map] at sp
  have eq : linear (v ∘ s.z) = linear (w ∘ s.z) := by
    rw [← s.orders.split_map,← s.orders.split_map,ev]
  obtain ⟨k,hk,uniq⟩ := linear_reindex sp eq
  have ev' : v.comp (s.perm k).rh = w := s.orders.uniq (by
    rw [RingHom.comp_assoc,← comp_rh,s.over,ev])
    (show v ∘ (s.perm k).rh ∘ s.z = w ∘ s.z by rw [s.eqn]; exact hk)
  refine ⟨k,AlgHom.ext (fun t ↦ P.injective (RingHom.congr_fun ev' t)),fun u hu ↦ uniq u ?_⟩
  have eu : v.comp (s.perm u).rh = w := congrArg (fun a ↦ P.j.comp a.toRingHom) hu
  change (v ∘ s.z) ∘ u = w ∘ s.z
  rw [Function.comp_assoc,← s.eqn,← eu]
  rfl

/-- Further relations. In particular apply with `Post.excises_etale`. -/
structure PostRelations : Prop where
  empty {R : Type} [CommRing R] {p : ℕ} (h : Ground R p)
    (D : PolynomialModel R p) (test : ∀ P : Post R p, IsEmpty (P.Pt D)) :
    V.Null Rel (single D)
  bij {R : Type} [CommRing R] {p : ℕ} (h : Ground R p)
    {D E : PolynomialModel R p} (f : E ⟶ D)
    (test : ∀ P : Post R p, Bijective (P.send f)) :
    V.W Rel (singleMap f)
  excise {R : Type} [CommRing R] {p : ℕ} (h : Ground R p)
    {W Y Z X : PolynomialModel R p} {b : W ⟶ Y} {i : Z ⟶ X} {a : W ⟶ Z} {f : Y ⟶ X}
    (w : a ≫ i = b ≫ f)
    (test : ∀ P : Post R p, Excises (P.send a) (P.send b) (P.send i) (P.send f)) :
    V.W Rel (pairMap b i a f w)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
