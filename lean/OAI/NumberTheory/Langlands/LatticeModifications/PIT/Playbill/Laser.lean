module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Glint
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage

/-! # Arithmetic of horizontal fee action at paid stations -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  (B : Playbill M D ι) {x y z : B.seeds.Obj}

/-- Across bonus-policy multiplier. -/
def Ray (f : B.Multiplier x y) :=
  B.Within f ∧ B.Across x y

namespace Ray
variable {B} {f g : B.Multiplier x y}

theorem zero (a : B.Across x y) : B.Ray (0 : B.Multiplier x y) :=
  ⟨MX.uses_zero,a⟩

theorem id : B.Ray (.id _ _ : B.Multiplier x x) :=
  ⟨MX.uses_id,rfl,le_rfl⟩

theorem add (h : B.Ray f) (k : B.Ray g) : B.Ray (f + g) :=
  ⟨MX.Uses.add h.1 k.1,h.2⟩

theorem neg (h : B.Ray f) : B.Ray (-f) :=
  ⟨by simpa [Within] using MX.Uses.smul h.1 (-1),h.2⟩

theorem sub (h : B.Ray f) (k : B.Ray g) : B.Ray (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem seq {g : B.Multiplier y z} (h : B.Ray f) (k : B.Ray g) : B.Ray (f.seq g) :=
  ⟨MX.Uses.seq h.1 k.1,h.2.1.trans k.2.1,h.2.2.trans k.2.2⟩

end Ray

/-- Raw horizontal fee arithmetic. -/
structure Facet : Prop where
  native {x y : _} (e : B.seeds.edge x y) : B.Across x y → B.Ray (B.grove.mx _ e)
  zero {x y : _} {t} : B.roll.live x t → B.roll.live y t →
    B.pays (0 : B.Multiplier x y) t = 0
  id {x : _} {t} : B.roll.live x t → B.pays (.id _ _ : B.Multiplier x x) t = 𝟙 _
  add {x y : _} {f g : B.Multiplier x y} {t} : B.Ray f → B.Ray g →
    B.roll.live x t → B.roll.live y t →
    B.pays (f + g) t = B.pays f t + B.pays g t
  seq {x y z : _} {f : B.Multiplier x y} {g : B.Multiplier y z} {t} :
    B.Ray f → B.Ray g → B.roll.live x t → B.roll.live y t → B.roll.live z t →
    B.pays (f.seq g) t = B.pays f t ≫ B.pays g t


variable (Y : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Mint B.reader.heart) (p : B.PrintFrame Y)

/-- Display action (specification by laser). -/
def act (f : B.Multiplier x y) :
    (B.studio.shadow Y).obj x ⟶ (B.studio.shadow Y).obj y :=
  Classical.epsilon (B.Performs Y p f)

/-- Representation of horizontal ray arrows in tester representations,
also extending all native edges. -/
structure Laser (p : B.PrintFrame Y) : Prop where
  facet : B.Facet
  performs {x y : _} {f : B.Multiplier x y} : B.Ray f → B.Performs Y p f (B.act Y p f)
  eq_of {x y : _} {f : B.Multiplier x y} {g} : B.Ray f → B.Performs Y p f g → B.act Y p f = g
  edge {x y : _} (e : B.seeds.edge x y) :
    B.act Y p (B.grove.mx _ e) = (B.studio.shadow Y).map e
  zero {x y : _} : B.act Y p (0 : B.Multiplier x y) = 0
  id {x : _} : B.act Y p (.id _ _ : B.Multiplier x x) = 𝟙 _
  add {x y : _} {f g : B.Multiplier x y} : B.Ray f → B.Ray g →
    B.act Y p (f + g) = B.act Y p f + B.act Y p g
  seq {x y z : _} {f : B.Multiplier x y} {g : B.Multiplier y z} :
    B.Ray f → B.Ray g → B.act Y p (f.seq g) = B.act Y p f ≫ B.act Y p g

variable {B Y p} {f g : B.Multiplier x y}

theorem Facet.sub (k : B.Facet) (h : B.Ray f) (j : B.Ray g)
    {t} (u : B.roll.live x t) (v : B.roll.live y t) :
    B.pays (f - g) t = B.pays f t - B.pays g t := by
  rw [eq_sub_iff_add_eq,← k.add (h.sub j) j u v,sub_add_cancel]

namespace Laser
variable (k : B.Laser Y p)
include k

theorem sub (h : B.Ray f) (j : B.Ray g) :
    B.act Y p (f - g) = B.act Y p f - B.act Y p g := by
  rw [eq_sub_iff_add_eq,← k.add (h.sub j) j,sub_add_cancel]

theorem equal (h : B.Ray f) (j : B.Ray g)
    (e : ∀ t, B.roll.live x t → B.roll.live y t → B.pays f t = B.pays g t) :
    B.act Y p f = B.act Y p g := by
  apply k.eq_of h
  intro t u v
  rw [e t u v]
  exact k.performs j t u v

theorem kill (h : B.Ray f) (e : ∀ t, B.roll.live x t → B.roll.live y t → B.pays f t = 0) :
    B.act Y p f = 0 := by
  rw [← k.zero]
  exact k.equal h (.zero h.2) fun t u v => (e t u v).trans (k.facet.zero u v).symm

end Laser
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill
