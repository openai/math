module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.LabOps

/-!
# Peak Axis: dawn rays
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter


namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

namespace Dawn
variable (d : Dawn v)

def yaw : v.Yaw := (Sway.const _ d.j, d.f)
def label := v.m.tag ((v.F.pack d.w, d.j), d.f)

@[simp] lemma label_yaw : v.head.label d.w d.yaw = d.label := by
  change v.m.tag ((_, Sway.limitHom _ (Sway.const _ d.j)), _) = _
  rw [Sway.limit_const]; rfl

lemma exists_label (h : v.head.Valid v.F) (z) (p : v.head.cone.Pos (qr z)) :
    ∃ d : Dawn v, d.label = z := by
  obtain ⟨x,b,s,rfl⟩ := h.surj z
  exact ⟨⟨x,Sway.limitHom _ b.1,b.2,s,p⟩,rfl⟩

lemma positive : v.head.pos d.w d.yaw := by
  rw [Heading.pos, label_yaw]; exact d.pos

lemma live (h : v.head.Valid v.F) : v.head.live d.w d.yaw :=
  h.live_of_pos d.support d.positive

def scale (t : ℚ) (p : 0 < t) : Dawn v where
  w := t • d.w
  j := t • d.j
  f := t • d.f
  support c h := by rw [Pi.smul_apply, d.support c h, smul_zero]
  pos := by
    rw [map_smul]
    change v.m.Q.cone.Pos (qr (v.m.tag (t • ((v.F.pack d.w, d.j),d.f))))
    rw [map_smul, map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact d.pos.smul (Rat.cast_pos.mpr p)

def unit (k : ℕ) : Dawn v := d.scale (mesh k) (mesh_pos k)

def step : Entry v.Years v.Yaw := ⟨d.w, fun _ => d.w, d.yaw⟩

def rate : ℚ →+ Entry v.Years v.Yaw where
  toFun t := ⟨t • d.w, fun _ => t • d.w, (Sway.const _ (t • d.j), t • d.f)⟩
  map_zero' := by simp; rfl
  map_add' := by intros; simp only [add_smul, map_add]; rfl

lemma rate_t (t : ℚ) (p : 0 < t) : d.rate t = (d.scale t p).step := rfl

lemma rate_one : d.rate 1 = d.step := by
  simp only [rate, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul]; rfl

lemma lab : v.head.lab (d.rate 1) = d.label :=
  d.rate_one ▸ d.label_yaw

@[instance_reducible]
def forge (s : Stock v) (n : ℕ) : Forge v.machine where
  n := n
  x := d.w
  mark := some 0
  net := .multi _
  allow y k m A u := u = s.spark (d.unit k) y m A

lemma axis (h : v.head.Valid v.F) (s : Stock v) : (d.forge s n).Axis v.st d.rate where
  nonneg := (h.bright (d.live h)).1.nonneg
  supports := d.support
  width := by rw [rate_one]; rfl
  year := by rw [rate_one]; rfl

lemma early (b : a.Ground n) (s) : (d.forge s n).Early v.st := by
  rintro _ (_|_)
  exact b.ahead

lemma stock (P : v.Envelope L) (s) (E k) :
    (d.forge s n).Stock v.st P.edict.guard E k :=
  .of_forall fun _ _ _ _ => ⟨_, s.rank _ _ _ _, trivial, rfl⟩

end Dawn
end Arena
end OAI.NumberTheory.Langlands.LatticeModifications.Peak
