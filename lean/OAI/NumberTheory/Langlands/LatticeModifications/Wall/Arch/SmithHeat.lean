module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Smith
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Sway

/-!
# Pulling invariant heights
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
open AG Space _root_.CategoryTheory Portico Crewed Shape

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {U : Space R.k}
  {M : Model O T} {src : U ⟶ M.space}
  (P : Arch M O' T' src)
  {J : Precision S} {J' : Precision S'}

open Filter in
lemma holds_shift [SwayAPI S] {P : Arch M O' T' src} {L : Layer S}
    {X : Model L T} {V : Space R.k} {v : V ⟶ X.space}
    (h : P.Holds J J') (σ : Shift X v M src)
    (hm : M.Valid) (hx : X.Valid) (loose : X.Loose J) :
    (P.preArch σ).Holds J J' := by
  intro n
  filter_upwards [h n, eventually_atTop.mpr loose.eventually] with m ⟨t, ht⟩ ⟨s⟩
  refine ⟨s, ?_⟩
  intro A B _ _ field x y nz f hf hf' e a ha hxy
  have square (z : V A) : src.app (σ.via.app z) = σ.map.map.app (v.app z) :=
    congrArg (fun g : _ ⟶ M.space => g.app z) σ.comm
  have base : M.flexBase.app (src.app (σ.via.app x)) = X.flexBase.app (v.app x) := by
    rw [square, shift_base _ σ.unit]
  have nz' : M.param.val (src.app (σ.via.app x)) ≠ 0 := by
    change core.proj R.p _ (M.flexBase.app _) ≠ 0
    rwa [base]
  let b := Actor.lower σ.map.layer.le a
  have eq {z z' : M.space A} (e : S.inputs A) {hb hb'}
      (he : z = z') : t.lift z e b hb = t.lift z' e b hb' := by cases he; rfl
  obtain ⟨e', a', h', move, actor⟩ := ht field (σ.via.app x) (σ.via.app y) nz' f hf
    (by rwa [base]) e b (by rw [base]; exact ha.lower _) (by
      rw [square y, ←hxy]
      exact (eq e (square x)).trans
        (σ.map.slack hx hm σ.unit s t _ _ _ _ (by
          rw [shift_base _ σ.unit]; exact ha.lower _)).symm)
  refine ⟨e', a', h', move, fun c hl hr hc =>
    actor (σ.total.arr.app c)
      ((congrArg _ hl).trans (σ.via.naturality ..))
      ((congrArg _ hr).trans (σ.via.naturality ..)) ?_⟩
  change Actor.lower _ c.val.actor = _
  rw [hc, Actor.lower_map]

variable {P} {w : VHeight (O'.param T')} {h : VHeight M.param} {m n : ℕ}

lemma baseVal (P : Arch M O' T' src) {A} (u : U A) :
    (O'.param T').val (P.tgt.app u) = M.param.val (src.app u) :=
  congrArg (core.proj R.p _) (P.base u)

def Conducts (P : Arch M O' T' src) (w : VHeight (O'.param T')) (h : VHeight M.param) : Prop :=
  ∀ (A : ValEnv R.k) (u : U A.R) hx hy, h A ⟨src.app u, hx⟩ = w A ⟨P.tgt.app u, hy⟩

private lemma val_eq (P : Arch M O' T' src) (k : Layer.Keeps J' n w)
    (A : ValEnv R.k) (u v : U A.R) (e : src.app u = src.app v) (hu hv) :
    w A ⟨P.tgt.app u, hu⟩ = w A ⟨P.tgt.app v, hv⟩ := by
  let a : (M.gd.restrict src).arr A.R := ⟨u, v, M.gd.id.app (src.app v),
    by rw [e]; exact M.gd.edge_id _⟩
  have edge : (M.gd.restrict src).Edge a u v := ⟨rfl, rfl⟩

  suffices ∀ {x y b} (_ : (O'.reframe T').gd.Edge (A := A.R) b x y) hx hy,
      w A ⟨x, hx⟩ = w A ⟨y, hy⟩ from this (edge.push P.map) hu hv
  rintro _ _ b ⟨rfl, rfl⟩ hx hy
  let h0 : b.actor.Fits (T'.nudge J' n (O'.t.app b.src) 0) := by erw [Trait.nudge_zero]; exact b.fits
  have move : O'.lift _ _ b.src h0 (T'.allowed_nudge _ _ _ _) = (O'.reframe T').gd.tgt.app b :=
    O'.lift_congr (T'.nudge_zero ..) rfl rfl
  exact (k A _ _ _ h0 hx (by rwa [move])).trans (congrArg _ (Subtype.ext move))

lemma conducts_exists (P : Arch M O' T' src) (k : Layer.Keeps J' n w)
    (r : w.Regular) :
    ∃ h, P.Conducts w h ∧ h.Regular := by
  have can (A : ValEnv R.k) (x : {x : M.space A.R // M.param.val x ≠ 0}) :
      ∃ z, (∀ (u : U A.R), src.app u = x.1 → ∀ hu, z = w A ⟨P.tgt.app u, hu⟩) ∧
        (IsUnit (M.param.val x.1) → z = 0) := by
    by_cases hu : IsUnit (M.param.val x.1)
    · exact ⟨0, fun _ hx _ => (r.unit _ _ (by rwa [P.baseVal, hx])).symm, fun _ => rfl⟩
    obtain ⟨u, he⟩ := P.cover.local_lift hu
    exact ⟨w A ⟨P.tgt.app u, by rw [P.baseVal, he]; exact x.2⟩,
      fun _ hv _ => val_eq P k A _ _ (he.trans hv.symm) _ _, by intro; contradiction⟩
  choose h c d using can
  refine ⟨h, fun A u _ => c A _ u rfl, ?_, fun {_} x hx => d _ ⟨x, hx⟩⟩
  intro A B e x hx hx'
  by_cases hu : IsUnit (M.param.val x)
  · exact (d A ⟨x, hx⟩ hu).trans (d B ⟨_, hx'⟩ (by rw [← M.param.map]; exact hu.map e.r.hom)).symm
  obtain ⟨u, rfl⟩ := P.cover.local_lift hu
  exact ((c A _ u rfl (by rwa [P.baseVal])).trans
    (r.map e (P.tgt.naturality _ u).symm _ (by rwa [P.baseVal, src.naturality]))).trans
    (c B _ _ (src.naturality ..) _).symm

open IsLocalRing in
private lemma residue_test {A : R.Alg} [IsLocalRing A] (x : M.space A)
    (h : ¬ IsUnit (M.param.val x)) :
    ∃ (B : R.Alg) (f : A ⟶ B), IsField B ∧ IsLocalHom f.hom ∧
      R.line.map f (M.flexBase.app x) = (0 : R.Coord B) := by
  let F := AlgebraicClosure (ResidueField A)
  let j := algebraMap (ResidueField A) F
  let g := j.comp (residue A)
  let := (g.comp (algebraMap R.k A)).toAlgebra
  let B := CommAlgCat.of R.k F
  let f : A ⟶ B := CommAlgCat.ofHom ⟨g, fun _ => rfl⟩
  have : CharP F R.p := charP_of_injective_algebraMap (algebraMap R.k _).injective _
  have : PerfectRing B R.p := IsAlgClosed.perfectRing F R.p
  refine ⟨B, f, Field.toIsField F, ⟨fun _ h => (isUnit_map_iff g _).mp h⟩, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (core.proj R.p B)).injective
  rw [← M.flexBase.naturality, show core.proj _ _ 0 = 0 from map_zero (core.proj R.p B).hom]
  change M.param.val _ = 0
  rw [← M.param.map]
  exact (congrArg j ((residue_eq_zero_iff _).mpr h)).trans (map_zero j)

lemma Conducts.keeps (c : P.Conducts w h) (r : h.Regular)
    (k : Layer.Keeps J' n w) {s : M.Slack J m} (t : P.Tests s J' n) :
    s.Keeps h := by
  intro A x e a ha hx hy
  have eq : M.param.val (s.lift x e a ha) = M.param.val x := by
    change core.proj R.p _ (O.t.app (M.map.app _)) = _
    erw [s.over, O.t_lift]; rfl
  by_cases hu : IsUnit (M.param.val x)
  · rw [r.unit _ _ hu, r.unit _ _ (by rwa [eq])]
  obtain ⟨u, rfl⟩ := P.cover.local_lift hu
  obtain ⟨v, hv⟩ := P.cover.local_lift (x := s.lift _ _ _ ha) (by rwa [eq])
  obtain ⟨_, f, hF, hf, h0⟩ := residue_test _ hu
  obtain ⟨_, _, hb, move, -⟩ := t hF u v hx f hf h0 e a ha hv.symm
  have h₁ : M.param.val (src.app v) ≠ 0 := by rwa [hv]
  have h₂ : (O'.param T').val (P.tgt.app v) ≠ 0 := by rwa [P.baseVal]
  exact (c A u hx (by rwa [P.baseVal])).trans
    ((k A _ _ _ hb _ (by rwa [move])).trans
    ((congrArg (w A) (Subtype.ext move)).trans
    ((c A v h₁ h₂).symm.trans (congrArg _ (Subtype.ext hv)))))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arch
