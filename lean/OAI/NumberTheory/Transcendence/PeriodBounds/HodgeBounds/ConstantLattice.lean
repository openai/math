module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SplitLabels
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.SpreadPackets
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic

/-!
# Constant block (lattices and arithmetic)

For *Arithmetic estimates* H, §10. Bare Tate (0,0) blocks can be everywhere
entered as ordinary blocks with a dummy variable. Use a line
with finite holes 0 and 1, center cusp 0; split systems and
frames in standard coordinates. Compare also Rill's
`Collar` for constructing nonconstant blocks from geometric data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Dummy

open MarkedSystems TopologicalSpace Matrix Filter

variable (T : Type) [TopologicalSpace T]

def dom : Opens (T × ℂ) :=
  ⟨{p | p.2 ≠ 0 ∧ p.2 ≠ 1},
    (isOpen_ne_fun continuous_snd continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)⟩

def markedLines : MarkedLines T where
  dom := dom T
  aux _ := 2
  aux_cont := continuous_const
  aux_mem _ := show (2:ℂ) ≠ 0 ∧ (2:ℂ) ≠ 1 by norm_num
  Y := dom T
  loc := id
  cover y := (show IsEvenlyCovered id y Unit from
    ⟨inferInstance, Set.univ, Set.mem_univ _, isOpen_univ, isOpen_univ,
      (Homeomorph.prodPUnit _).symm, fun _ => rfl⟩).to_isEvenlyCovered_preimage
  surj := Function.surjective_id

variable (I : Type) [DecidableEq I] [Fintype I]

def bell : Bell (markedLines T) I where
  Name := I
  note i _ := Pi.single i 1
  local_note _ _ _ := Eventually.of_forall fun _ _ => rfl

lemma bell_spans : (bell T I).Spans := by
  intro y hy
  unfold Bell.SpansAt
  rw [← top_le_iff, ← (Pi.basisFun ℚ I).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨y,hy,.refl rfl, i, ?_⟩
  ext j
  simp [bell, Pi.basisFun_apply, Pi.single_apply, apply_ite]

def brass : MarkedBlock (markedLines T) I where
  change _ _ _ := 1
  change_same _ := rfl
  change_trans _ _ _ _ _ := (one_mul _).symm
  change_local _ _ _ := Eventually.of_forall fun _ _ => rfl
  gen := bell T I
  dual := bell T I
  spans := bell_spans T I
  spans_dual := bell_spans T I
  gen_move _ _ _ _ _ := by rw [Units.val_one, one_mulVec]; rfl
  dual_move _ _ _ _ _ := by rw [inv_one, Units.val_one, transpose_one, one_mulVec]; rfl

variable (A : Type) [CommRing A] [Algebra ℚ A]

open Classical in
def cage : PuncturedLineData A where
  holes := {0, 1}
  aux := 2
  sep := by simp
  clear := by
    have : IsUnit (2:A) := by
      simpa only [map_ofNat] using (show IsUnit (2:ℚ) by norm_num).map (algebraMap ℚ A)
    simp [this, show (2:A) - 1 = 1 by ring]

lemma mem_hole {d : A} : d ∈ (cage A).holes ↔ d = 0 ∨ d = 1 := by simp [cage]

theorem cusp : (cage A).cusp := (mem_hole A).mpr (.inl rfl)

variable {A} [Nontrivial A]

open Classical in
def hole (d : A) : ℂ := if d = 0 then 0 else 1

omit [Algebra ℚ A] [Nontrivial A] in
lemma hole_zero : hole (0:A) = 0 := ite_eq_left rfl

omit [Algebra ℚ A] in
lemma hole_one : hole (1:A) = 1 := ite_eq_right one_ne_zero

lemma hole_map (x : A →+* ℂ) {d : A} (hd : d ∈ (cage A).holes) :
    x d = hole d := by
  rcases (mem_hole A).mp hd with rfl | rfl
  · rw [map_zero, hole_zero]
  · rw [map_one, hole_one]

lemma holes_distinct {i j : A} (hi : i ∈ (cage A).holes) (hj : j ∈ (cage A).holes)
    (e : hole i = hole j) : i = j := by
  rcases (mem_hole A).mp hi with rfl | rfl <;>
    rcases (mem_hole A).mp hj with rfl | rfl <;>
    simp_all [hole_zero, hole_one]

variable (A) [Digit]

@[implicit_reducible] def blockModel : UnmarkedBlock A T where
  I := I
  C := cage A
  tower := { T := fun _ => split _ _, lower := fun _ => splitMap _ _ }
  P := markedLines T
  brass := brass T I
  hole d _ := hole d.1
  hyper := by
    classical
    simp [PuncturedLineData.large, cage]
  cont _ := continuous_const
  disjoint _ _ _ e := Subtype.ext (holes_distinct (Subtype.property _) (Subtype.property _) e)
  centered d _ := by simp [hole]
  puncturedLine t z := by
    change z ≠ 0 ∧ z ≠ 1 ↔ _
    simp [Subtype.forall, mem_hole, hole_zero, hole_one]

def notes : (blockModel T I A).Notes := fun n p i =>
  let g : (blockModel T I A).group n := badge (R := (cage A).B) p
  g.val *ᵥ fun j => ((Pi.single i 1 : I → ℤ) j : DigitRing n)

variable {A T} (x : T → A →+* ℂ)

def plot (y : (markedLines T).Y) : (cage A).B →+* ℂ :=
  (cage A).ptHom (x ((markedLines T).base y)) ((markedLines T).z y) (by
    intro i hi
    rw [isUnit_iff_ne_zero, sub_ne_zero]
    rcases (mem_hole A).mp hi with rfl | rfl
    · rw [map_zero]
      exact ((markedLines T).mem y).1
    · rw [map_one]
      exact ((markedLines T).mem y).2)

def frames : (blockModel T I A).Frames := fun n y =>
  (eye (plot x y) (1 : GL I (DigitRing n))).toRingHom

theorem shown (s : Set T) (hx : ∀ a, ContinuousOn (fun t => x t a) s) :
    (blockModel T I A).ShownOn s x (frames I x) where
  hole d _ _ := hole_map _ d.2
  aux _ _ := map_ofNat _ _
  lies n y _ := by
    constructor
    · intro r
      change plot x y (algebraMap A _ r) = _
      rw [plot, PuncturedLineData.ptHom_base]; rfl
    · change plot x y (cage A).w = _
      rw [plot, PuncturedLineData.ptHom_w]; rfl
  cont n b := by
    let u : Set (markedLines T).Y := (markedLines T).base ⁻¹' s
    change ContinuousOn (fun y => plot x y ((b : GL I (DigitRing n) → (cage A).B) 1)) u
    rw [continuousOn_iff_continuous_domRestrict]
    apply (cage A).continuous_family (fun y : u => plot x y)
    · intro a
      simp_rw [plot, PuncturedLineData.ptHom_base]
      exact continuousOn_iff_continuous_domRestrict.mp
        ((hx a).comp (markedLines T).continuous_base.continuousOn fun _ h => h)
    · simp_rw [plot, PuncturedLineData.ptHom_w]
      exact (markedLines T).continuous_z.comp continuous_subtype_val
  change n y z p _ := by
    have : y = z := Subtype.ext p
    subst z
    rw [UnmarkedBlock.turn, MarkedBlock.change_same, map_one, Torsor.push_one]
  lower {m n} h y _ := RingHom.ext fun b => by
    let g : GL I (DigitRing n) →* GL I (DigitRing m) := GeneralLinearGroup.map (DigitRing.low h)
    change plot x y ((b : GL I (DigitRing m) → (cage A).B) (g 1)) = _
    rw [map_one]; rfl

theorem inTune (b : A →+* qbar) (σ : qbar →+* ℂ) (t : T) :
    (blockModel T I A).MatchesFrame (notes T I A) b σ t (frames I x) := by
  intro n p _ g y _ _ e i
  have gmul : g * badge (R := (cage A).B) p = 1 := by
    change (split (cage A).B _).push g (σ.comp p) =
      (eye _ 1).toRingHom at e
    rw [← badge_comp σ, ← badge_push, e, badge_eye]
  unfold notes
  dsimp only
  rw [mulVec_mulVec, ← Units.val_mul, gmul, Units.val_one, one_mulVec]
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Dummy
