module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Pad
public import OAI.Combinatorics.Langlands.LogSize

/-!
# Carry counting in a pad

For a multiplier `a`, collect lifts of all discrepancies after
multiplication, and of the corresponding shadow discrepancies.
A bin in each coordinate specifies (1) a label modulo a denominator
of `a`, (2) an archimedean box.
Two outcomes falling in the same bins have integral difference of
small size, so the pad spacing applies and gives equal carries.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open NumberField

namespace Pad

open Combinatorics.Langlands

variable {E : Type} [Field E] [NumberField E]
  {A A' B : Type} [AddCommGroup A] [AddCommGroup A'] [AddCommGroup B]
  {π : B →+ A} {τ : B →+ A'}
  {p : Pad E B} (X : p.Print π) (Y : p.Print τ)
  {m : B → B} {a : E}

/-- Carries at the target prefix. -/
def carries (m : B → B) : Set B :=
  {b | τ b = 0 ∧ ∃ u u' v v',
    b = m (X.put u - X.put u') - (Y.put v - Y.put v')}

private lemma diff (u u' : A) :
    ∃ x y : 𝓞 E, p.D.reads x (X.put u - X.put u') ∧ p.D.cell p.screen y ∧
      p.line x y ∧ house (x : E) ≤ 2 * X.bound ∧ house (y : E) ≤ 2 * X.bound := by
  obtain ⟨_,_,a,b,c,h,g⟩ := X.written u
  obtain ⟨_,_,a',b',c',h',g'⟩ := X.written u'
  rw [two_mul]
  exact ⟨_, _, p.D.sub a a', p.D.cell_sub b b', p.sub c c',
    (Mesh.house_sub ..).trans (add_le_add h h'), (Mesh.house_sub ..).trans (add_le_add g g')⟩

/-- A lift for a carry. -/
structure Parcel (p : Pad E B) (a : E) (r s : ℝ) where
  x : 𝓞 E
  y : 𝓞 E
  z : 𝓞 E
  w : 𝓞 E
  xy : p.line x y
  zw : p.line z w
  x_bd : house (x : E) ≤ 2 * r
  y_bd : house (y : E) ≤ 2 * r
  z_bd : house (z : E) ≤ 2 * s
  w_bd : house (w : E) ≤ 2 * s
  shadow : p.D.cell p.screen (a * y - w)

variable {r s : ℝ}

def Parcel.first (P : Parcel p a r s) : E := a * P.x - P.z

def Parcel.second (P : Parcel p a r s) : E := a * P.y - P.w

private lemma parcel (h : p.Stamp m a) (b : carries X Y m) :
    ∃ P : Parcel p a X.bound Y.bound, p.D.reads P.first b := by
  obtain ⟨b,_,u,u',v,v',rfl⟩ := b
  obtain ⟨x,y,xr,yr,xy,hx,hy⟩ := diff X u u'
  obtain ⟨z,w,zr,wr,zw,hz,hw⟩ := diff Y v v'
  exact ⟨⟨x,y,z,w,xy,zw,hx,hy,hz,hw,p.D.cell_sub (h.shadow yr) wr⟩,
    p.D.sub (h.lifts xr) zr⟩

namespace Parcel

variable (P Q : Parcel p a r s)

private lemma lined (t : 𝓞 E) :
    p.line (t * P.x - p.d * P.z) (t * P.y - p.d * P.w) :=
  p.sub (p.mul P.xy _) (p.mul P.zw _)

private lemma line_diff (h : p.Stamp m a)
    {i j : 𝓞 E} (e : P.first - Q.first = (i : E))
    (e' : P.second - Q.second = (j : E)) :
    p.line i j := by
  obtain ⟨t,ht⟩ := h.clear
  apply p.cancel
  convert p.sub (P.lined t) (Q.lined t) using 1 <;> apply Subtype.ext
  · change (p.d:E) * i = (t:E) * P.x - p.d * (P.z:E) - ((t:E) * Q.x - p.d * (Q.z:E))
    rw [← e, ← ht]
    unfold first
    ring
  · change (p.d:E) * j = (t:E) * P.y - p.d * (P.w:E) - ((t:E) * Q.y - p.d * (Q.w:E))
    rw [← e', ← ht]
    unfold second
    ring

private lemma bound (σ : E →+* ℂ) (x z : 𝓞 E)
    (hx : house (x : E) ≤ 2 * r) (hz : house (z : E) ≤ 2 * s) :
    ‖σ (a * x - z)‖ ≤ ‖σ a‖ * (2 * r) + 2 * s := by
  rw [map_sub,map_mul]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((norm_embedding_le_house ..).trans hx) (norm_nonneg _))
    ((norm_embedding_le_house ..).trans hz)

variable {T : Type} (tag : 𝓞 E → T) (u : (E →+* ℂ) → ℝ)

/-- Two labels, two archimedean boxes. -/
def code (gap : ℝ) : (T × T) × Bin.Codes u × Bin.Codes u :=
  ((tag P.x, tag P.y), Bin.id u gap P.first, Bin.id u gap P.second)

omit [NumberField E] in
private lemma integral_diff
    (ht : ∀ x y, tag x = tag y → ∃ i : 𝓞 E, a * ((x : E) - y) = (i : E))
    {x y z w : 𝓞 E} (h : tag x = tag y) :
    ∃ i : 𝓞 E, a * x - z - (a * y - w) = (i : E) := by
  obtain ⟨i,hi⟩ := ht _ _ h
  exact ⟨i - z + w, show _ = (i : E) - z + w by rw [← hi]; ring⟩

private lemma collision (h : p.Stamp m a)
    (ht : ∀ x y, tag x = tag y → ∃ i : 𝓞 E, a * ((x : E) - y) = (i : E))
    (hu : ∀ σ, ‖σ a‖ * (2 * r) + 2 * s ≤ Y.gap * u σ)
    (hc : P.code tag u Y.gap = Q.code tag u Y.gap)
    (hf : p.D.cell τ.ker (P.first - Q.first)) :
    P.first = Q.first := by
  obtain ⟨i,hi⟩ : ∃ i : 𝓞 E, P.first - Q.first = (i : E) :=
    integral_diff tag ht (congrArg (fun z => z.1.1) hc)
  obtain ⟨j,hj⟩ : ∃ j : 𝓞 E, P.second - Q.second = (j : E) :=
    integral_diff tag ht (congrArg (fun z => z.1.2) hc)
  have ez : i = 0 := by
    apply Y.space _ _ (P.line_diff Q h hi hj)
    · rw [← hi]
      apply Bin.close (u := u) Y.pos
      · exact fun σ => (bound σ _ _ P.x_bd P.z_bd).trans (hu σ)
      · exact fun σ => (bound σ _ _ Q.x_bd Q.z_bd).trans (hu σ)
      exact congrArg (fun z => z.2.1) hc
    · rw [← hj]
      apply Bin.close (u := u) Y.pos
      · exact fun σ => (bound σ _ _ P.y_bd P.w_bd).trans (hu σ)
      · exact fun σ => (bound σ _ _ Q.y_bd Q.w_bd).trans (hu σ)
      exact congrArg (fun z => z.2.2) hc
    · rwa [← hi]
    · rw [← hj]
      exact p.D.cell_sub P.shadow Q.shadow
  exact sub_eq_zero.mp (hi.trans (by rw [ez]; rfl))

end Parcel

/-- Carry count, in log units. -/
theorem charge (h : p.Stamp m a)
    {T : Type} [Finite T] (tag : 𝓞 E → T)
    (ht : ∀ x y, tag x = tag y → ∃ i : 𝓞 E, a * ((x : E) - y) = (i : E))
    (u : (E →+* ℂ) → ℝ) (h1 : ∀ σ, 1 ≤ u σ)
    (hu : ∀ σ, ‖σ a‖ * (2 * X.bound) + 2 * Y.bound ≤ Y.gap * u σ) :
    logSize (carries X Y m) ≤
      2 * Real.log (Nat.card T) + 4 * ∑ σ, Real.log (6 * u σ) := by
  choose P hr using parcel X Y h
  have inj : Function.Injective (fun b => (P b).code tag u Y.gap) := by
    intro b c e
    have he : (P b).first = (P c).first := by
      apply Parcel.collision Y (P b) (P c) tag u h ht hu e
      exact ⟨_,τ.ker.sub_mem b.property.1 c.property.1,p.D.sub (hr b) (hr c)⟩
    apply Subtype.ext
    exact p.D.single (he ▸ hr b) (hr c)
  have hc := log_nat_mono (Nat.card_le_card_of_injective _ inj)
  rw [Nat.card_coe_set_eq] at hc
  apply hc.trans
  have : Nonempty T := ⟨tag 0⟩
  have : Nonempty (Bin.Codes u) := ⟨Bin.id u 0 0⟩
  rw [log_card_prod, log_card_prod, log_card_prod]
  have hi := Real.log_le_log (by exact_mod_cast (Nat.card_pos (α := Bin.Codes u)))
    (Bin.card h1)
  rw [Real.log_pow, Real.log_prod] at hi
  · push_cast at hi
    linarith only [hi]
  · intro σ _
    have : 0 < u σ := lt_of_lt_of_le zero_lt_one (h1 σ)
    positivity

end Pad
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
