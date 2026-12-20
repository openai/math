module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.On

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
  {v : FinEmb K p} {J : ℤ} (P : WPrism v J)

abbrev incl := Algebra.linearMap P.T P.F

def O : P.Lattice := P.incl.range

def lat (x : P.T) := P.O ⊔ P.I x

/-- Canonical lattice scaled by y, still modulo x -/
def cut (x y : P.T) := P.ι y ⊡ P.O ⊔ P.I x

variable {x y z : P.T} {a b : P.F} {L : P.Lattice}

lemma mem_O : a ∈ P.O ↔ ∃ x, P.ι x = a := Iff.rfl

lemma ι_O (x : P.T) : P.ι x ∈ P.O := P.mem_O.mpr ⟨x,rfl⟩

lemma O_lat (x : P.T) : P.O ≤ P.lat x := le_sup_left

lemma ι_lat (x z : P.T) : P.ι z ∈ P.lat x := P.O_lat _ (P.ι_O z)

lemma on_lat (x : P.T) : P.On x (P.lat x) := le_sup_right

lemma on_cut (x y : P.T) : P.On x (P.cut x y) := le_sup_right

lemma lat_pad (d : x ∣ y) : P.lat y ⊔ P.I x = P.lat x := by
  rw [lat,lat,sup_assoc,sup_eq_right.mpr (P.I_mono d)]

lemma lat_mono (d : x ∣ y) : P.lat y ≤ P.lat x := by
  rw [← P.lat_pad d]; exact le_sup_left

lemma mem_lat : a ∈ P.lat x ↔ ∃ t, P.atX x a = P.atX x (P.ι t) := by
  simp [lat, mem_pad, mem_O]

lemma lat_one : P.lat 1 = ⊤ :=
  top_unique fun a _ => (P.on_lat 1).of_zero (P.atX_one a)


lemma On.scale_lat {P : WPrism v J} {x : P.T} {L : P.Lattice} {a : P.F}
    (h : P.On x L) (ha : a ∈ P.lat x) : a ⊡ L ≤ L := by
  obtain ⟨t,e⟩ := P.mem_lat.mp ha
  exact h.scale_le e (scale_ι _ _)

lemma lat_mul (ha : a ∈ P.lat x) (hb : b ∈ P.lat x) : a*b ∈ P.lat x :=
  (P.on_lat x).scale_lat ha (in_scale _ hb)


lemma mem_cut : a ∈ P.cut x y ↔ ∃ t, P.atX x a = P.atX x (P.ι (y*t)) := by
  simp [cut, mem_pad, mem_scale, mem_O]

lemma cut_lat (x y : P.T) : P.cut x y ≤ P.lat x :=
  sup_le_sup (scale_ι _ _) le_rfl

lemma cut_shift {u : P.Fˣ} (x : P.T) (e : (u:P.F) = P.ι y) :
    P.cut x y = u ◉ P.lat x := by
  rw [cut,lat,shift_sup,P.I_shift,← e,unit_scale]

lemma ι_cut (h : P.Clean x) : P.ι z ∈ P.cut x y ↔ z ∈ box x y := by
  rw [mem_cut, mem_box]
  simp only [P.atX_ι h]
  constructor
  · rintro ⟨a,b,e⟩
    exact ⟨b,a,sub_eq_iff_eq_add.mp e⟩
  · rintro ⟨a,b,rfl⟩
    exact ⟨b,a,add_sub_cancel_right ..⟩


lemma scale_lat_cut (x y : P.T) :
    P.ι y ⊡ P.lat x ≤ P.cut x y := by
  rw [lat,scale_sup]
  exact sup_le_sup le_rfl (scale_ι _ _)

lemma cut_le (h : P.On x L) (k : P.ι y ∈ L) : P.cut x y ≤ L :=
  sup_le (scale_le.mpr (fun a ha => mul_comm a _ ▸
    h.scale_lat (P.O_lat x ha) (in_scale a k))) h

lemma cut_order (e : y ∈ box x z) : P.cut x y ≤ P.cut x z := by
  refine P.cut_le (P.on_cut x z) ?_
  obtain ⟨a,b,rfl⟩ := mem_box.mp e
  exact P.mem_cut.mpr ⟨b, by simp [P.atX_self]⟩


lemma rix_cut (h : P.Clean x) (y : P.T) :
    rix (P.cut x y) (P.lat x) = mult x y := by
  symm
  refine rix_via P.incl (fun _ _ => (P.ι_cut h).symm) (fun z _ => P.ι_lat _ _) ?_
  intro a ha
  obtain ⟨t,e⟩ := P.mem_lat.mp ha
  exact ⟨t,trivial, (P.on_cut _ _).of_zero (by rw [map_sub,e]; exact sub_self _)⟩

lemma step_of_mult (h : P.Clean x) {u : P.Fˣ} (e : (u:P.F) = P.ι y) {n : ℕ}
    (m : mult x y = P.q ^ n) : StepCost u (P.lat x) (n * P.μ) := by
  rw [StepCost, ← P.cut_shift x e, P.gap_eq (P.cut_lat _ _)]
  have r := (P.rix_cut h y).trans m
  exact ⟨linked_of_le (P.cut_lat _ _) (r ▸ pow_ne_zero _ P.q_ne), P.len_pow r⟩

end OAI.NumberTheory.RankCircuits.WPrism
