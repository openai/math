module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Move
public import OAI.NumberTheory.Transcendence.Geo.Blowup.Smooth

/-!
# Blowup moves

Produce moves from geometric blowups, at any point over
a smooth point where the center is neat.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory Scheme IdealSheafData AffineSpace

variable {X Y : Scheme.{0}} {π : X ⟶ Sp k} {p : Y ⟶ X}
  {I : X.IdealSheafData} {y : Y}

def site {x : X} (h : π.SmoothAt x) : Place k := ⟨X, x, π, h⟩

lemma site_scalar (hx : π.SmoothAt (p y)) (hy : (p ≫ π).SmoothAt y) :
    (p.mapOs y).comp (site hx).scalar = (site hy).scalar := by
  rw [Place.scalar_eq, Place.scalar_eq]
  simp only [site, Hom.comp_mapOs]
  rfl

omit [CharZero k] in
lemma substitution (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    {ι κ : Type} [Finite ι] [Finite κ] {z : ι → X.Os (p y)} {w : κ → X.Os (p y)}
    (hc : π.Coord (p y) (Sum.elim z w)) (hi : gen z = I.stalk (p y)) :
    ∃ (i : ι) (v : ι → Y.Os y),
      (p ≫ π).Coord y (Sum.elim v (p.mapOs y ∘ w)) ∧
      van (v i) = (I.stalk (p y)).map (p.mapOs y) ∧
      p.mapOs y (z i) = v i ∧
      ∀ j, j ≠ i → p.mapOs y (z j) = v i * v j := by
  let S : Set (ι ⊕ κ) := Set.range Sum.inl
  have eq : Set.range (fun i : S => Sum.elim z w i.val) = Set.range z := by
    change Set.range (Sum.elim z w ∘ (Subtype.val : S → _)) = _
    rw [Set.range_comp, Subtype.range_val]
    exact (Set.range_comp (Sum.elim z w) Sum.inl).symm
  obtain ⟨_, ⟨i, rfl⟩, u, e, hu, ee⟩ := b.exists_coord y fg hc
    (C := S) (by rw [eq, ← hi]; rfl)
  rw [stalk_comap] at ee
  refine ⟨i, u ∘ Sum.inl, ?_, ee.symm, ?_, fun j hj => ?_⟩
  · convert hu using 1
    ext (j | j)
    · rfl
    simpa [blowCoords, S] using congrFun e.symm (.inr j)
  · simpa [blowCoords_self] using congrFun e.symm (.inl i)
  · simpa [blowCoords, S, hj] using congrFun e.symm (.inl j)

lemma passive_smooth (b : I.IsBlowup p) (e : I.stalk (p y) = ⊤) : p.SmoothAt y :=
  (b.etaleAt (by rwa [mem_support_iff_stalk_ne_top, not_ne_iff])).smoothAt

lemma blow_smooth (hx : π.SmoothAt (p y))
    (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    (hc : Neat (P := site hx) (I.stalk (p y))) : (p ≫ π).SmoothAt y := by
  by_cases e : I.stalk (p y) = ⊤
  · exact (passive_smooth b e).comp hx
  obtain ⟨_, hc⟩ := hc
  obtain ⟨z, hz, eq⟩ := hc e
  obtain ⟨_, hw⟩ := hz.exists_chart
  obtain ⟨_, _, hy, _⟩ := substitution b fg (π := π) hw.coord eq
  exact hy.smoothAt

def blowMove {π' : Y ⟶ Sp k}
    (hx : π.SmoothAt (p y)) (hy : π'.SmoothAt y) (e : p ≫ π = π')
    (b : I.IsBlowup p) (fg : FGAt (p y) I.stalk)
    (hc : Neat (P := site hx) (I.stalk (p y))) :
    Move (site hx) (site hy) where
  C := I.stalk (p y)
  φ := p.mapOs y
  neat := hc
  scalar := by subst π'; exact site_scalar ..
  passive h _ _ _ hz := by subst π'; exact Hom.Coord.precomp hz (passive_smooth b h)
  isLocal _ := inferInstanceAs (IsLocalHom (p.mapOs y))
  changeCoord _ _ _ _ _ _ _ hz := by subst π'; exact substitution b fg hz

end OAI.NumberTheory.Transcendence.Resolution
