module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place.PlaceOps

/-! Moving operators along wire-preserving injections. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

theorem OnlyAt.map {I J : Type*} {i : I} {s t : Finset I} (h : OnlyAt i s t)
    (f : I ↪ J) : OnlyAt (f i) (s.map f) (t.map f) := by
  intro j hs ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp ht
  cases f.injective hyx
  exact congrArg f (h _ hx hy)

namespace Place

variable {I T : Type*} {a : I → T}

theorem map_congr (s : Finset I) {p q : Place a a} (h : ∀ i ∈ s, p i = q i) :
    s.map p.emb = s.map q.emb := by
  ext i
  simp only [Finset.mem_map, emb_apply]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(h _ hx).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,h _ hx⟩

@[simp]
theorem map_one (s : Finset I) : s.map (1 : Place a a).emb = s :=
  s.map_refl

theorem map_mul (p q : Place a a) (s : Finset I) :
    s.map (p*q).emb = (s.map q.emb).map p.emb :=
  (s.map_map _ _).symm

@[simp]
theorem val_inv_val (e : (Place a a)ˣ) (i : I) : e.val (e⁻¹.val i) = i := by
  rw [← mul_apply]
  simp

@[simp]
theorem inv_val_val (e : (Place a a)ˣ) (i : I) : e⁻¹.val (e.val i) = i := by
  rw [← mul_apply]
  simp

@[simp]
theorem map_val_inv_val (e : (Place a a)ˣ) (s : Finset I) :
    (s.map e⁻¹.val.emb).map e.val.emb = s := by rw [← map_mul]; simp

@[simp]
theorem map_inv_val_val (e : (Place a a)ˣ) (s : Finset I) :
    (s.map e.val.emb).map e⁻¹.val.emb = s := by rw [← map_mul]; simp

end Place

universe u
variable {W k : Type u} [CommRing k] {P : Pool W}

namespace Model

variable (d : Model k P)

@[simp]
theorem move_val_inv_val (e : P.Moveˣ) (x : d.R) :
    d.move e.val (d.move e⁻¹.val x) = x := by
  rw [← move_mul]
  simp [move_one]

@[simp]
theorem move_inv_val_val (e : P.Moveˣ) (x : d.R) :
    d.move e⁻¹.val (d.move e.val x) = x := by
  rw [← move_mul]
  simp [move_one]

theorem move_injective (p : P.Move) : Function.Injective (d.move p) := by
  classical
  intro x y h
  obtain ⟨s,hx⟩ := d.cover x
  obtain ⟨t,hy⟩ := d.cover y
  obtain ⟨e,he⟩ := p.approximate (s ∪ t)
  rw [← d.move_congr hx (fun i hi => he i (Finset.subset_union_left hi)),
      ← d.move_congr hy (fun i hi => he i (Finset.subset_union_right hi))] at h
  simpa using congrArg (d.move e⁻¹.val) h

end Model

variable {M : Type u} {m : M → Model k P}

theorem Token.GoodAt.of_move {c : Token m} {i : P.I} {a : M}
    {t : Finset P.I} {y} (p : P.Move)
    (h : c.GoodAt (p i) a (t.map p.emb) ((m a).move p y)) : c.GoodAt i a t y := by
  intro s x hx ho
  apply (m a).move_injective p
  rw [map_mul, map_mul]
  exact h _ _ (c.move p hx) (ho.map p.emb)

theorem Token.GoodAt.move {c : Token m} {i : P.I} {a : M}
    {t : Finset P.I} {y} (h : c.GoodAt i a t y)
    (hy : y ∈ (m a).onWord t) (p : P.Move) :
    c.GoodAt (p i) a (t.map p.emb) ((m a).move p y) := by
  classical
  obtain ⟨e,he⟩ := p.approximate (insert i t)
  have he' (j) (hj : j ∈ t) := he j (Finset.mem_insert_of_mem hj)
  rw [← he _ (Finset.mem_insert_self _ _), ← Place.map_congr _ he',
    ← (m a).move_congr hy he']
  apply Token.GoodAt.of_move e⁻¹.val
  simpa using h

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
