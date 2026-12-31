module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Lit
public import OAI.NumberTheory.Langlands.LatticeModifications.ButtonsSunray
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

/-! # Wedge of horizontal ray directions -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Lab Euler

/-- Address of an axis. -/
@[ext]
structure Fee where
  width : Qty
  yaw : ℚ

namespace Fee

variable (F : Face) {a : ℚ} {I σ : Type}

abbrev Live (a : ℚ) (u : Fee) := XP.Live F a u.width u.yaw

abbrev pace (u : Fee) : ℚ →+ Entry I ℚ := XP.pace u.width u.yaw

def label (u : Fee) : Option F → ℚ := duo (F.pack u.width) u.yaw

def stencil (u : σ → Fee) : Stencil σ (Option F) where
  origin := 0
  dir i := (u i).label F

def atLabel (z : Option F → ℚ) : Fee :=
  ⟨F.extend (fun i => z (some i)), z none⟩

def corner (i : F) (b : ℚ) : Fee :=
  ⟨axis i.val, b⟩

@[simp] lemma corner_label (i : F) (b : ℚ) :
    (corner F i b).label F = duo (axis i) b :=
  label_axis F 0 b i

@[simp] lemma label_atLabel (z : Option F → ℚ) : (atLabel F z).label F = z := by
  simp [atLabel,label]
  ext (_|_) <;> rfl

variable {F}

lemma lab (u : Fee) :
    (head F a).lab (u.pace (I := I) 1) = u.label F := by
  simp [pace, XP.pace, Heading.lab]
  rfl

lemma atLabel_label {u : Fee} (hu : F.supports u.width) :
    atLabel F (u.label F) = u :=
  Fee.ext hu.extend_pack rfl

lemma live_atLabel (n : F.Nonempty) (ha : 0 < a) {z}
    (pos : (wedge F a).cone.Pos (qr z)) : (atLabel F z).Live F a := by
  refine (head_valid n ha).live_of_pos (F.supports_extend _) ?_
  show (wedge F a).cone.Pos (qr ((atLabel F z).label F))
  rwa [label_atLabel]

lemma height {u : Fee} (hu : u.Live F a) (s : ℕ → ℕ) : u.width.height s = F.light s := by
  rw [Qty.height, Qty.lit_white hu.white]; rfl

lemma sunray (n : F.Nonempty) {u : Fee} (hu : u.Live F a) : F.Sunray u.width := by
  obtain ⟨i, hi⟩ := n
  obtain ⟨k, hk⟩ := hu.white.positive i.1 (Finset.mem_image_of_mem _ hi)
  exact ⟨hu.white.supports, hu.white.nonneg, fun e => hk.ne' (congrFun e _)⟩

lemma live_corner (unary : ∃ r, F.slots = {r}) {b : ℚ}
    (zero : 0 ≤ b) (le : b ≤ a) (i : F) : (corner F i b).Live F a :=
  live_axis zero le unary.choose_spec.subset i

end Fee

variable (F : Face) (a : ℚ)

def fan : (wedge F a).Ray → Fee := fun i => Fee.atLabel F i.val

lemma fan_stencil : Fee.stencil F (fan F a) = (wedge F a).stencil := by
  unfold Fee.stencil Plank.stencil
  simp [fan]

variable {F a}

lemma fan_live (unary : ∃ r, F.slots = {r}) (pos : 0 < a)
    (i : (wedge F a).Ray) : (fan F a i).Live F a := by
  suffices ∃ u : Fee, u.Live F a ∧ u.label F = i.val by
    obtain ⟨u,h,e⟩ := this
    rwa [fan, ← e, Fee.atLabel_label h.white.supports]
  rcases wedge_mem.mp i.property with ⟨j,e⟩ | ⟨j,e⟩
  · exact ⟨_, Fee.live_corner unary le_rfl pos.le j, by rwa [Fee.corner_label]⟩
  · exact ⟨_, Fee.live_corner unary pos.le le_rfl j, by rwa [Fee.corner_label]⟩

lemma fan_enters (n : F.Nonempty) (pos : 0 < a) :
    (Fee.stencil F (fan F a)).route.Enters (orthant _) (wedge F a).cone := by
  have : Nonempty F := n.to_subtype
  rw [fan_stencil]
  exact (wedge_full pos).stencil.enters

lemma fan_covers (n : F.Nonempty) (pos : 0 < a) :
    (Fee.stencil F (fan F a)).Covers (wedge F a).cone := by
  have : Nonempty F := n.to_subtype
  rw [fan_stencil]
  exact (wedge_full pos).stencil.covers

variable (F)

def rail : F → Fee := fun i => Fee.corner F i 0

lemma rail_live (unary : ∃ r, F.slots = {r}) (pos : 0 < a)
    (i : F) : (rail F i).Live F a :=
  Fee.live_corner unary le_rfl pos.le i

lemma rail_route : (Fee.stencil F (rail F)).route = Route.ofRat (only ℚ) := by
  have H : (Fee.stencil F (rail F)).mat = only ℚ := by
    refine LinearMap.ext fun z => ?_
    rw [← sum_smul_axis z]
    simp only [map_sum,map_smul,Stencil.mat_axis]
    simp [Fee.stencil,rail]
  have E : (Fee.stencil F (rail F)).origin = 0 := rfl
  refine Route.ext fun z => ?_
  simp [Stencil.route_apply,H,E]

end OAI.NumberTheory.Langlands.LatticeModifications.XP
