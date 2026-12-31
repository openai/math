module

public import OAI.NumberTheory.Langlands.EN.Thermo
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Pads

import OAI.NumberTheory.Langlands.EN.ReadLine

/-!
# Marker temperatures and scope in a tile
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands EN Lab Digit Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play

variable {I : Type} (P : I → Prop) [DecidablePred P] {p n b M : ℕ}

/-- Columns lit up temperature +t or left at background −t. -/
def lights (t : ℝ) : Track I n := fun i _ _ => if P i then t else -t

lemma lights_good (t : ℝ) : Good p (lights P t : Track I n) :=
  ⟨fun _ _ => OK.const _, fun _ _ _ _ _ _ => le_rfl⟩

def bulb (p n : ℕ) :
    Vec p n I ≃+ Vec p n {i // P i} × Vec p n {i // ¬P i} :=
  { Equiv.piEquivPiSubtypeProd P _ with map_add' := fun _ _ => rfl }

variable [Fact p.Prime] [Fintype I]

lemma lights_project (t : ℝ) :
    project (bulb P p n).toAddMonoidHom (sheet p (lights P t)) =
      direct (scalar p _ t) (scalar p _ (-t)) := by
  let e := (bulb P p n).toAddMonoidHom
  funext u
  change (blocks _).map (DA.loc p e) =
    dprod (bar p _ (t * exp (-u))) (bar p _ (-t * exp (-u)))
  rw [←blocks_bar, ←blocks_bar]
  ext y
  obtain ⟨x, rfl⟩ := DA.loc_surjective (f := e) p (bulb P p n).surjective y
  rw [←Submodule.mem_comap, Submodule.comap_map_eq_of_injective (DA.loc_injective p (f := e)
    (bulb P p n).injective), mem_dprod]
  simp only [mem_blocks, ←LinearMap.comp_apply, ←DA.loc_comp]
  unfold Track.depth lights
  simp only [stair.const]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [ite_eq_left i.property] using! h i.val,
      fun i => by simpa only [ite_eq_right i.property] using! h i.val⟩
  · intro h i
    split_ifs with hp
    · exact h.1 ⟨i, hp⟩
    · exact h.2 ⟨i, hp⟩

def bulbGate :
    Gate (ofFinite (Vec p n I))
      ((ofFinite (Vec p n {i // P i})).prod (ofFinite (Vec p n {i // ¬P i}))) :=
  gate (bulb P p n).toEquiv

namespace Player

variable [API] {G : Geo finiteKit} (m : Player p G)

lemma play_lights (t : ℝ) :
    push (bulbGate (n:=n) P) (m.play (sheet p (lights P t))) =
      anchor G _ t ⊗ₑ anchor G _ (-t) := by
  refine (m.relabel (bulb P p n) (lights_good P t).reg.shell).symm.trans ?_
  rw [lights_project, m.prod (scalar_shell t) (scalar_shell _), m.play_scalar,
    m.play_scalar]

variable {A : Type} [Finite A] [Nonempty A] (w : Wire p I b A) (B : Dress p I)

lemma pads_mid {x y z : Track I (b * M)}
    (hx : Good p x) (hy : Good p y) (mid : z = (1 / 2 : ℝ) • (x + y)) :
    m.pads w B z = interp (m.pads w B x) (m.pads w B y) (1 / 2) := by
  have hz : Good p z := mid ▸ (hx.add hy).smul (by norm_num)
  have h := dist_interp_sq_le (m.pads w B x) (m.pads w B y) (m.pads w B z)
    (t := 1 / 2) (by norm_num) (by norm_num)
  rw [dist_pads _ _ _ hx.tiled hz.tiled, dist_pads _ _ _ hy.tiled hz.tiled,
    dist_pads _ _ _ hx.tiled hy.tiled, 
    show x - z = (1 / 2:ℝ) • (x - y) by rw [mid]; module,
    show y - z = (-1 / 2:ℝ) • (x - y) by rw [mid]; module,
    energy_smul, energy_smul] at h
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (h.trans_eq (by ring)) (sq_nonneg _)))).symm

end Player

def bulbPiece :
    Piece (ofFinite (Vec p n I)) (ofFinite (Vec p n {i // P i})) :=
  ⟨_, bulbGate P⟩

variable [API] {G : Geo finiteKit} (m : Player p G)

/-- Two-temperature signal on one tile. -/
lemma Player.lights_eq (t : ℝ) :
    m.play (sheet p (lights P t : Track I n)) =
      warm (readLine G (bulbPiece P) (2 * t)) (-t) := by
  rw [readLine, ←push_warm]

  rw [warm_tens, warm_anchor, show 2 * t+-t = t by ring]
  apply push_injective (bulbPiece P).coord
  simpa using! m.play_lights (n := n) P t

variable {A : Type} [AddCommGroup A] [Finite A]

def repeated (S : AddSubgroup A) (M : ℕ) : AddSubgroup (Fin M → A) :=
  .pi Set.univ fun _ => S

omit [API] in
lemma coset (S : AddSubgroup A) (x y : A) :
    Piece.coset S x = Piece.coset S y ↔ x - y ∈ S := by
  rw [Piece.coset_apply, Piece.coset_apply]
  exact eq_comm.trans (QuotientAddGroup.eq.trans (by rw [sub_eq_add_neg, add_comm]))

omit [API] in
lemma attach_coset (S : AddSubgroup A) (x y : A × (Fin M → A)) :
    Piece.coset (repeated S (M + 1)) (attach M A x) =
        Piece.coset (repeated S (M + 1)) (attach M A y) ↔
      (Piece.coset S).prod (Piece.coset (repeated S M)) x =
        (Piece.coset S).prod (Piece.coset (repeated S M)) y := by
  change _ ↔
    (Piece.coset S x.1, Piece.coset (repeated S M) x.2) =
    (Piece.coset S y.1, Piece.coset (repeated S M) y.2)
  rw [coset, Prod.mk.injEq, coset, coset]
  change (Fin.cons x.1 x.2 - Fin.cons y.1 y.2 : Fin (M + 1) → A) ∈ repeated S (M + 1) ↔ _
  simp [repeated, AddSubgroup.mem_pi, Fin.forall_fin_succ]

def LightsUp (w : Wire p I b A) (B : Dress p I) (S : AddSubgroup A) : Prop :=
  ∀ x y, ((w (B.act b x) : A) - w (B.act b y) ∈ S) ↔ ∀ i, P i → x i = y i

namespace Player

variable (w : Wire p I b A) (B : Dress p I)
variable {S T : AddSubgroup A} {t : ℝ}

lemma pads_lights (h : LightsUp P w B S) (ht : 0 ≤ t) :
    m.pads w B (lights P t : Track I (b * M)) =
      warm (readLine G (.coset (repeated S M)) (2 * t)) (-t) := by
  induction M with
  | zero =>
    let e : Gate (ofFinite (Fin 0 → A)) finiteKit.unit :=
      ⟨⟨fun _ => default, fun _ i => Fin.elim0 i,
        fun _ => funext fun i => Fin.elim0 i, fun _ => Subsingleton.elim ..⟩, trivial⟩
    exact push_injective e (Subsingleton.elim ..)
  | succ M ih =>
    have e : push w (m.run B (lights P t)) =
        warm (readLine G (.coset S) (2 * t)) (-t) := by
      rw [run, ←push_trans, m.lights_eq P, push_warm]
      refine congrArg (warm · (-t)) ?_
      have f (x y : Vec p b I) : Piece.coset S (w (B.act b x)) =
          Piece.coset S (w (B.act b y)) ↔ bulbPiece P x = bulbPiece P y := by
        rw [coset]
        refine (h x y).trans ?_
        exact ⟨fun k => funext fun i => k i.val i.property,
          fun k i hi => congrFun k ⟨i, hi⟩⟩
      exact push_readLine G _ _ _ (fun x y => (f x y).symm) (by positivity)
    change push (attach M A) (push w (m.run B (lights P t)) ⊗ₑ m.pads w B (lights P t)) = _
    rw [ih, e, ←warm_tens, push_warm]
    refine congrArg (warm · (-t)) ?_
    rw [←readLine_prod]
    exact push_readLine G _ _ _ (fun x y => (attach_coset S x y).symm) (by positivity)

theorem pads_thermo (Q : I → Prop) [DecidablePred Q] (ht : 0 ≤ t)
    (h : LightsUp P w B S) (k : LightsUp Q w B T) (z : Track I (b * M))
    (mid : z = (1 / 2:ℝ) • (lights P t + lights Q t)) :
    m.pads w B z = thermo G (repeated S M) (repeated T M) t := by
  rw [m.pads_mid _ _ (lights_good P t) (lights_good Q t) mid,
    m.pads_lights P _ _ h ht, m.pads_lights Q _ _ k ht]
  have iso : Isometry (fun x : St G (Fin M → A) => warm x (-t)) :=
    Isometry.of_dist_eq (fun _ _ => dist_warm ..)
  exact (iso.interp _ _ _).symm

end Player

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play
