module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Site
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.SumAsymptotics
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor ThermalPrice Filter Topology
open scoped Classical

structure VolumeData where
  /-- λ, thermal parameter -/
  t : ℝ
  price : Thermal t
  side : Side

def VolumeData.flip (b : VolumeData) : VolumeData := { b with side := b.side.flip }
def VolumeData.hub (b : VolumeData) (h : ℝ) : Plane := b.side.hub h

theorem VolumeData.tpos (b : VolumeData) : 0 < b.t := b.price.tpos

@[simp] theorem VolumeData.flip_t (b : VolumeData) : b.flip.t = b.t := rfl
@[simp] theorem VolumeData.flip_price (b : VolumeData) : b.flip.price = b.price := rfl
@[simp] theorem VolumeData.flip_side (b : VolumeData) : b.flip.side = b.side.flip := rfl

@[simp] theorem VolumeData.flip_flip (b : VolumeData) : b.flip.flip = b := by simp [VolumeData.flip]

namespace PortLayout

def bank (m : PortLayout) : Layout Plane m.port := m.net.map wall

def scene (m : PortLayout) (p : Plane) (X : Type) : Layout Plane (X × m.port) :=
  (Layout.atom p X).prod m.bank

theorem bank_rel (m : PortLayout) (a : Plane) (x y : m.port) :
    m.bank.rel a x y ↔ ∀ r, wall r = a → m.net.rel r x y :=
  Layout.rel_map ..

theorem bank_rel_wall (m : PortLayout) (r : ℝ) (x y : m.port) :
    m.bank.rel (wall r) x y ↔ m.net.rel r x y :=
  Layout.rel_map_of_injective _ _ wall_injective ..

theorem scene_rel (m : PortLayout) (p : Plane) (X : Type) (a : Plane) (x y : X × m.port) :
    (m.scene p X).rel a x y ↔ (a = p → x.1 = y.1) ∧ m.bank.rel a x.2 y.2 := Iff.rfl

theorem bank_supp (m : PortLayout) :
    m.bank.supp ⊆ m.sites.image wall := by
  rw [bank, Layout.supp_map]
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.mem_image_of_mem _ ((m.mem_sites y).mpr (.inr hy))

theorem scene_supp (m : PortLayout) (p : Plane) (X : Type) :
    (m.scene p X).supp ⊆ (↑(insert p (m.sites.image wall)) : Set Plane) := by
  intro a ha
  rw [Finset.mem_coe, Finset.mem_insert]
  rcases Layout.supp_prod _ _ ha with h | h
  · exact Or.inl (Layout.supp_atom _ _ h)
  · exact Or.inr (m.bank_supp h)

theorem prod_bank (m n : PortLayout) : (m.prod n).bank = m.bank.prod n.bank :=
  Layout.map_prod ..

theorem atom_bank (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (atom y X).bank = Layout.atom (wall y) X :=
  Layout.map_atom ..

end PortLayout

namespace Gen

variable {X : Type}

/-- Exponential price at a finite hub. -/
def face (g : Gen X) [Finite X] (b : VolumeData) (h : ℝ) : ℝ :=
  if _ : Nonempty X then
    b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat)
  else 0

/-- Prelimit expression. -/
def fee (g : Gen X) [Fintype X] (b : VolumeData) (h : ℝ) : ℝ :=
  Real.log (g.face b h) - (h + b.t / 2) * Real.log (Fintype.card X)

/-- Volume per dimension, infimum along the hub line; zero for empty register. -/
def vol (g : Gen X) [Fintype X] (b : VolumeData) : ℝ :=
  ⨅ h, g.fee b h

/-- Total volume. -/
def total (g : Gen X) [Fintype X] (b : VolumeData) : ℝ :=
  Fintype.card X * g.vol b

variable (g : Gen X) (b : VolumeData) (h : ℝ)

theorem vec_ne [Nonempty X] : vec g.mat ≠ 0 := by
  intro he
  have hm : g.mat = 0 := Matrix.ext fun i j => congrFun he (i,j)
  rcases g.surj (fun _ => 1) with ⟨v, hv⟩
  rw [hm, Matrix.zero_mulVec] at hv
  exact zero_ne_one (congrFun hv Classical.ofNonempty)

theorem face_eq [Finite X] [Nonempty X] :
    g.face b h = b.price.ρ (g.portLayout.scene (b.hub h) X) (vec g.mat) :=
  dite_eq_left ‹_›

theorem face_pos [Finite X] [Nonempty X] : 0 < g.face b h := by
  rw [face_eq]
  exact b.price.pos _ g.vec_ne

theorem face_empty [Finite X] [IsEmpty X] : g.face b h = 0 := by
  rw [face, dite_eq_right (not_nonempty_iff.mpr ‹_›)]

variable [Fintype X]

theorem fee_empty [IsEmpty X] : g.fee b h = 0 := by
  simp [fee, face_empty]

theorem vol_empty [IsEmpty X] : g.vol b = 0 := by
  simp [vol, fee_empty]

theorem total_empty [IsEmpty X] : g.total b = 0 := by
  simp [total]

theorem fee_mass {w : ℝ} (hw : 0 < w) :
    SumAsymptotics.mass (Fintype.card X) (g.fee b h) w (h + b.t / 2) = g.face b h ^ w⁻¹ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [face_empty, Real.zero_rpow, hw.ne']
  · exact SumAsymptotics.mass_rpow (by positivity) (g.face_pos b h) hw

end Gen

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
