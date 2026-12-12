module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
public import OAI.NumberTheory.Transcendence.Curves.Cover.IsChange
import OAI.NumberTheory.Transcendence.Groups.Affine.Null


@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems

namespace Charter

variable {A G K L P E R : Type} [CommRing A] [Algebra ℚ A] [Group G]
  [Field K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K] [Field L]
  [CommRing P] [Algebra K P] [CommRing E] [Algebra L E] [CommRing R]
  {C : PuncturedLineData A} {T : Torsor C.B G}

/-- P: original torsor ring.
T: torsor ring on chart A used for Kit syntax (e.g., chart restriction).
E: extension of scalars in P, where the frame coefficients are chosen.
Test pair: points giving the same point of P, and matching the
specified constants. -/
structure Sync (l : L →+* qbar) (i : P →+* T) (j : P →+* E)
    (σ : qbar →+* R) (x : T →+* R) (y : E →+* R) : Prop where
  field (t : L) : y (algebraMap L E t) = σ (l t)
  point (p : P) : y (j p) = x (i p)

variable (k : K →ₐ[ℚ] A) (b : A →+* qbar)
variable (m : K →+* L) (l : L →+* qbar) (i : P →+* T) (j : P →+* E)

structure Dispatch (e : E → List (qbar × T)) : Prop where
  code {R : Type} [CommRing R] (σ : qbar →+* R) (x : T →+* R) (y : E →+* R)
    (h : Sync l i j σ x y) (w : E) :
    price σ x (e w) = y w
  ready [Fintype G] (f : Parts G E)
    (u : G → P → P) (v : G → E →+* E)
    (iv : ∀ g p, i (u g p) = T.act g (i p))
    (jv : ∀ g p, j (u g p) = v g (j p))
    (fix : ∀ g t, v g (algebraMap L E t) = algebraMap L E t)
    (sound : f.Sound id)
    (deck : ∀ g, f.Deck g id (v g⁻¹)) :
    Ready C T (f.map e) b true
  has {R : Type} [CommRing R] (σ : qbar →+* R) (x : T →+* R)
    (hx : LinesUp C T b true σ x) : ∃! y, Sync l i j σ x y

theorem charter
    (comm : ∀ t, i (algebraMap K P t) = origin C T (k t))
    (over : ∀ t, b (k t) = l (m t))
    (h : IsChange m j) :
    ∃ e, Dispatch b l i j e := by
  have spell (w : E) : ∃ s, ∀ {R : Type} [CommRing R] (σ : qbar →+* R)
      (x : T →+* R) (y : E →+* R) (h : Sync l i j σ x y),
      price σ x s = y w := by
    -- as Manifest.span (Island)
    induction w using h.induction with
    | smul t a =>
      refine ⟨[(l t, i a)], fun σ x y H => ?_⟩
      simp [price, Algebra.smul_def, H.field, H.point]
    | add _ _ hw hz =>
      obtain ⟨s,hs⟩ := hw
      obtain ⟨r,hr⟩ := hz
      refine ⟨s++r, fun σ x y H => ?_⟩
      rw [map_add, ← hs σ x y H, ← hr σ x y H]
      simp [price]
  choose e code using spell
  have has {R : Type} [CommRing R] (σ : qbar →+* R) (x : T →+* R)
      (hx : LinesUp C T b true σ x) : ∃! y, Sync l i j σ x y := by
    have ag (t) : (x.comp i) (algebraMap K P t) = (σ.comp l) (m t) := by
      have ht : IsAlgebraic ℚ (k t) :=
        ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) t).isIntegral.map k).isAlgebraic
      rw [RingHom.comp_apply, comm, hx _ (fun _ => ht), over, RingHom.comp_apply]
    exact ⟨h.lift _ _ ag, ⟨h.lift_algebraMap _ _ ag, h.lift_apply _ _ ag⟩,
      fun y hy => h.hom_ext (fun t => hy.field t |>.trans (h.lift_algebraMap _ _ ag t).symm)
        (fun a => hy.point a |>.trans (h.lift_apply _ _ ag a).symm)⟩
  refine ⟨e, fun σ x y H w => code w σ x y H, ?_, has⟩
  intro _ f u v iv jv fix sound deck R _ σ x hx
  obtain ⟨y,H,_⟩ := has σ x hx
  have ink (x y) (H : Sync l i j σ x y) : price σ x ∘ e = ⇑y :=
    funext fun _ => code _ _ _ _ H
  constructor
  · rw [Parts.map_sound_iff, ink _ _ H]
    exact sound.map y
  intro g
  have H' : Sync l i j σ (T.push g x) (y.comp (v g⁻¹)) := by
    constructor
    · simp [fix, H.field]
    · simp [← jv, H.point, iv]
  rw [Parts.map_deck_iff, ink _ _ H, ink _ _ H']
  exact (deck g).map y

open scoped TensorProduct

/-- Use arbitrary complex analytic centers, not just packet points.
Auxiliary specialization for LinesUp; direct Nullstellensatz. -/
lemma spot [Algebra.FiniteType ℚ A] (y : A →ₐ[ℚ] ℂ) :
    ∃ b : A →+* qbar, ∀ x, IsAlgebraic ℚ x → y x = (b x : ℂ) := by
  let z : qbar ⊗[ℚ] A →ₐ[qbar] ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) y (fun _ _ => Commute.all ..)
  obtain ⟨p,hp,hz⟩ := Ideal.exists_le_maximal _ (RingHom.ker_isPrime z).ne_top
  obtain ⟨u,rfl⟩ := Groups.exists_algHom_ker qbar qbar (A := qbar ⊗[ℚ] A) (m := p) hp
  refine ⟨u.toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom, fun x hx => ?_⟩
  let c : qbar := ⟨_, mem_algebraicClosure_iff.mpr (hx.algHom y)⟩
  suffices h : u (1 ⊗ₜ[ℚ] x) = c by exact congrArg Subtype.val h.symm
  change _ = algebraMap qbar qbar c
  rw [← u.commutes c, ← sub_eq_zero, ← map_sub]
  change _ ∈ RingHom.ker u
  apply hz
  simp [z,c]
end Charter

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
