/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

def Fog (x y : ℝ) (c : A.Chip) : Prop :=
  ∃ j, x < rho p j * (A.g.cell c.i).a ∧ rho p j * (A.g.cell c.i).b < y

variable {A} {x y r s : ℝ} {c : A.Chip}
lemma Fog.mono (h : A.Fog x y c) (l : r ≤ x) (u : y ≤ s) : A.Fog r s c :=
  let ⟨j,a,b⟩ := h
  ⟨j,l.trans_lt a,b.trans_le u⟩

lemma Fog.lt (h : A.Fog x y c) : x < y :=
  let ⟨_,a,b⟩ := h
  a.trans ((mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..)).trans b)

lemma Fog.shift (h : A.Fog x y c) (k : ℤ) :
    A.Fog (x * rho p k) (y * rho p k) c := by
  obtain ⟨j,a,b⟩ := h
  refine ⟨k+j, ?_⟩
  rw [rho_add,mul_assoc,mul_assoc,mul_comm x,mul_comm y]
  exact ⟨mul_lt_mul_of_pos_left a (rho_pos ..),mul_lt_mul_of_pos_left b (rho_pos ..)⟩

lemma layer_at (I : Band) (j : ℤ) :
    A.g.At I c.i j ↔
    I.a < rho p j * (A.g.cell c.i).a ∧ rho p j * (A.g.cell c.i).b < I.b := by
  rw [Mesh.At,Band.Inside,Mesh.layer,Band.a_scale _ (rho_pos ..),Band.b_scale _ (rho_pos ..)]


lemma fog_band (I : Band) : A.Fog I.a I.b c ↔ c.i ∈ A.g.active I := by
  simp only [Mesh.mem_active, layer_at, Fog]

lemma fog_prefix {I : Band} (sm : Slim p I) (h : c.i ∈ A.g.active I) :
    A.Fog I.a y c ↔ rho p (A.g.lap I c.i) * (A.g.cell c.i).b < y := by
  refine ⟨?_,fun u => ⟨_,(Mesh.lap_at h).left,u⟩⟩
  rcases le_total I.b y with l|l
  · exact fun _ => (Mesh.lap_at h).right.trans_le l
  rintro ⟨j,a,b⟩
  rwa [((layer_at I _).mpr ⟨a,b.trans_le l⟩).lap sm]

lemma fog_sep {I : Band} (sm : Slim p I) (h : A.Fog x I.b c) (l : I.a ≤ x) :
    ¬ A.Fog I.a x c := by
  obtain ⟨j,a,b⟩ := h
  have k := (layer_at I _).mpr ⟨l.trans_lt a,b⟩
  rw [fog_prefix sm k.active, k.lap sm]
  exact not_lt.mpr (a.trans (mul_lt_mul_of_pos_left (A.g.cell _).lt (rho_pos ..))).le

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def fog (x y : ℝˢ) : z.Flag p := ★[A := z.atlas p](A.Fog x y)

variable {c : z.Cell p} {x y r s : ℝˢ}

lemma fog_lt : c ∈ z.fog x y → x < y := by astd; exact Atlas.Fog.lt

lemma fog_mono (l : r ≤ x) (u : y ≤ s) : c ∈ z.fog x y → c ∈ z.fog r s := by
  astd with l u; exact fun h => Atlas.Fog.mono h l u

lemma fog_shift (x y) (k : ℤˢ) :
    z.fog (x * p.num ^ k) (y * p.num ^ k) = z.fog (p := p) x y := by
  astd
  funext c; apply propext
  refine ⟨fun h => ?_,fun h => h.shift k⟩
  change a₀.Fog (x * rho p k) (y * rho p k) c at h
  have e : rho p k * rho p (-k) = 1 := by rw [← rho_add,add_neg_cancel,rho,zpow_zero]
  simpa only [mul_assoc,e,mul_one] using h.shift (-k)

lemma fog_sep (hx : 0 < x) (l : x ≤ y) (u : r ≤ x * p.num) :
    c ∈ z.fog y r → c ∉ z.fog x y := by
  astd with hx l u
  intro h
  exact Atlas.fog_sep (I := ⟨x,r,hx,l.trans_lt (Atlas.Fog.lt h)⟩)
    (by simpa [Slim,mul_comm] using u) h l


end Params
end OAI.NumberTheory.RankCircuits.Square
