import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.UrysohnsLemma

/-!
Local frames have continuous transition ratios. Sections transport along homotopies.
-/

namespace OAI.Topology.LocalSections

open scoped _root_.Topology
open Function Set Filter
noncomputable section

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace G] [CommGroup G]

/-- G-bundle on R. -/
structure FrameSystem (R : Set X) (G : Type) [TopologicalSpace G] [CommGroup G] where
  isFrame : X → (X → G) → Prop
  cover : ∀ x ∈ R, ∃ p, isFrame x p
  eventually_frame : ∀ x ∈ R, ∀ p, isFrame x p → ∀ᶠ y in 𝓝[R] x, isFrame y p
  transition : ∀ x ∈ R, ∀ p q, isFrame x p → isFrame x q → ContinuousWithinAt (p / q) R x

variable {R A : Set X} {f : Y → X} {B : Set Y}

namespace FrameSystem

/-- Global continuous section. -/
def HasSection (F : FrameSystem R G) (p : X → G) : Prop :=
  ∀ x ∈ R, ∀ q, F.isFrame x q → ContinuousWithinAt (p / q) R x

def Trivial (F : FrameSystem R G) : Prop := ∃ p, F.HasSection p

variable (F : FrameSystem R G)

def sub (h : A ⊆ R) : FrameSystem A G where
  isFrame := F.isFrame
  cover _ i := F.cover _ (h i)
  eventually_frame _ i _ t := (F.eventually_frame _ (h i) _ t).filter_mono (nhdsWithin_mono _ h)
  transition _ i _ _ g k := (F.transition _ (h i) _ _ g k).mono h

/-- Having a section along f. Used *when* f is continuous on B into R. Equivalent then to
triviality of the pullback. -/
def Along (f : Y → X) (B : Set Y) (p : Y → G) : Prop :=
  ∀ y ∈ B, ∀ q, F.isFrame (f y) q → ContinuousWithinAt (p / (q ∘ f)) B y

def TrivialAlong (f : Y → X) (B : Set Y) : Prop := ∃ p, F.Along f B p

def pull (c : ContinuousOn f B) (e : MapsTo f B R) : FrameSystem B G where
  isFrame y p := ∃ q, F.isFrame (f y) q ∧ p = q ∘ f
  cover x i := let ⟨q, h⟩ := F.cover _ (e i)
               ⟨_, q, h, rfl⟩
  eventually_frame y i p t := by
    rcases t with ⟨q, w, rfl⟩
    exact (((c _ i).tendsto_nhdsWithin e).eventually
      (F.eventually_frame _ (e i) _ w)).mono fun z h => ⟨q, h, rfl⟩
  transition x i p q g k := by
    rcases g with ⟨w, g, rfl⟩
    rcases k with ⟨u, k, rfl⟩
    exact (F.transition _ (e i) _ _ g k).comp (c _ i) e

lemma trivialAlong_const (x : X) : F.TrivialAlong (fun _ : Y => x) B := by
  refine ⟨1, fun y _ p _ => ?_⟩
  exact continuousAt_const.continuousWithinAt (f := fun _ => 1 / p x)

lemma trivialAlong_id : F.TrivialAlong id R ↔ F.Trivial := Iff.rfl

variable {F} {Z : Type} [TopologicalSpace Z]

lemma TrivialAlong.comp {g : Z → Y} {U : Set Z}
    (h : F.TrivialAlong f B) (k : ContinuousOn g U) (m : MapsTo g U B) :
    F.TrivialAlong (f ∘ g) U := by
  obtain ⟨s, t⟩ := h
  exact ⟨s ∘ g, fun x i p d => (t _ (m i) _ d).comp (k _ i) m⟩

lemma TrivialAlong.congr {g} (h : F.TrivialAlong f B) (k : EqOn f g B) : F.TrivialAlong g B := by
  obtain ⟨p, d⟩ := h
  have e (q : X → G) : EqOn (p / (q ∘ g)) (p / (q ∘ f)) B :=
    fun y i => by simp [k i]
  exact ⟨p, fun y i q u => (d _ i _ ((k i).symm ▸ u)).congr (e q)
    (e q i)⟩

lemma Trivial.pull {c e} (h : (F.pull (B := B) (f := f) c e).Trivial) :
    F.TrivialAlong f B := by
  obtain ⟨p, t⟩ := h
  exact ⟨p, fun y i q j => t y i _ ⟨q, j, rfl⟩⟩

end FrameSystem

/-- Every such bundle has a section. -/
def AllTrivial (R : Set X) (G : Type) [TopologicalSpace G] [CommGroup G] : Prop :=
  ∀ F : FrameSystem R G, F.Trivial

theorem AllTrivial.of_retract (h : AllTrivial B G)
    (c : ContinuousOn f B) (m : MapsTo f B R) {g : X → Y}
    (d : ContinuousOn g R) (n : MapsTo g R B)
    (e : EqOn (f ∘ g) id R) : AllTrivial R G :=
  fun _ => (((h (.pull _ c m)).pull.comp d n).congr e)

end

end OAI.Topology.LocalSections

/-! ## Transport a section along a homotopy -/

namespace OAI.Topology.LocalSections

open scoped _root_.Topology
open Function Set Filter
noncomputable section

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
  {A : Set X} {R : Set Y} {F : FrameSystem R G}

namespace FrameSystem

/-- One step along base map f → g, in chart p, where the need for p is local to where f → g is
active. -/
private lemma push {f g : X → Y}
    (c : ContinuousOn g A) (m : MapsTo g A R)
    (p : Y → G)
    (h : ∀ x ∈ A, f =ᶠ[𝓝 x] g ∨ F.isFrame (f x) p ∧ F.isFrame (g x) p)
    (i : F.TrivialAlong f A) : F.TrivialAlong g A := by
  obtain ⟨q, d⟩ := i
  let u := (q / (p ∘ f)) * (p ∘ g)
  refine ⟨u, fun x t y l => ?_⟩
  rcases h x t with w|w
  · have b : u / (y ∘ g) =ᶠ[𝓝 x] q / (y ∘ f) :=
      w.mono fun z j => by simp [u,j]
    exact (d x t _ (w.self_of_nhds.symm ▸ l)).congr_of_eventuallyEq
      (b.filter_mono nhdsWithin_le_nhds) b.self_of_nhds
  rw [show u / (y ∘ g) = (q / (p ∘ f)) * ((p/y) ∘ g) by
    exact mul_div_assoc _ _ _]
  exact (d _ t _ w.1).mul
    ((F.transition _ (m t) _ _ w.2 l).comp (c _ t) m)

private def TransportsLocally (F : FrameSystem R G) (A : Set X) (H : X × ℝ → Y)
    (t : ℝ) (U : Set X) : Prop :=
  ∃ J ∈ 𝓝 t, ∀ K ⊆ J, Convex ℝ K →
    ∀ (f g : X → ℝ), Continuous f → MapsTo f A K →
      F.TrivialAlong (fun x => H (x, f x)) A →
      Continuous g → MapsTo g A K →
      ∃ e : X → ℝ, Continuous e ∧ MapsTo e A K ∧
        F.TrivialAlong (fun x => H (x, e x)) A ∧
        ∀ x, x ∈ U ∨ f x = g x → e x = g x

variable {t : ℝ} {U V : Set X} {H : X × ℝ → Y}

omit [IsTopologicalGroup G] in
private lemma transportsLocally_empty : TransportsLocally F A H t ∅ :=
  ⟨univ, univ_mem, fun _ _ _ f _ c m b _ _ =>
    ⟨f, c, m, b, fun _ i => i.resolve_left (·.elim)⟩⟩

omit [IsTopologicalGroup G] in
private lemma TransportsLocally.mono (h : TransportsLocally F A H t V) (w : U ⊆ V) :
    TransportsLocally F A H t U := by
  obtain ⟨J, j, d⟩ := h
  refine ⟨J, j, fun K s i f g c m b l n => ?_⟩
  obtain ⟨e, p, q, r, a⟩ := d K s i f g c m b l n
  exact ⟨e, p, q, r, fun x u => a x (u.imp_left (fun y => w y))⟩

omit [IsTopologicalGroup G] in
private lemma TransportsLocally.union (h : TransportsLocally F A H t U)
    (k : TransportsLocally F A H t V) :
    TransportsLocally F A H t (U ∪ V) := by
  obtain ⟨J, j, d⟩ := h
  obtain ⟨L, u, d'⟩ := k
  refine ⟨J ∩ L, inter_mem j u, fun K s i f g c m b l n => ?_⟩
  obtain ⟨e, p, q, r, a⟩ := d K (s.trans inter_subset_left) i f g c m b l n
  obtain ⟨z, p, q, r, y⟩ := d' K (s.trans inter_subset_right) i e g p q r l n
  exact ⟨z, p, q, r, fun x v => y x (v.elim
    (fun w => w.elim (fun g => .inr (a x (.inl g))) .inl)
    (fun w => .inr (a x (.inr w))))⟩

variable [T4Space X]

private lemma transportsLocally_local
    (c : ContinuousOn H (A ×ˢ (univ : Set ℝ)))
    (m : MapsTo H (A ×ˢ (univ : Set ℝ)) R)
    (x : X) (a : x ∈ A) :
    ∃ V ∈ 𝓝[A] x, TransportsLocally F A H t V := by
  have b : (x, t) ∈ A ×ˢ (univ : Set ℝ) := ⟨a, trivial⟩
  obtain ⟨p, j⟩ := F.cover _ (m b)
  have n := ((c _ b).tendsto_nhdsWithin m).eventually
    (F.eventually_frame _ (m b) p j)
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at n
  obtain ⟨U, i, J, w, r⟩ := Filter.mem_prod_iff.mp n
  obtain ⟨L, l, uL⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp i
  obtain ⟨W, v, e, h⟩ := exists_mem_nhds_isClosed_subset l
  obtain ⟨V, d, g, o⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr v)

  obtain ⟨ρ, z, z', k⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl g (show Disjoint (interior W)ᶜ V from
      Set.disjoint_left.mpr fun _ q y => q (o y))
  refine ⟨V, mem_nhdsWithin_of_mem_nhds d, J, w, fun K D I f f' p₀ m₀ t₀ p₁ m₁ => ?_⟩
  let G' := fun y => (1 - ρ y)*f y + ρ y*f' y
  have cG' : Continuous G' :=
    ((continuous_const.sub ρ.continuous).mul p₀).add (ρ.continuous.mul p₁)
  have mG' : MapsTo G' A K := fun y h => I (m₀ h) (m₁ h)
    (sub_nonneg.mpr (k y).2) (k y).1 (sub_add_cancel _ _)
  refine ⟨G', cG', mG', ?_, fun y emp => ?_⟩
  · let u := fun y => (y, G' y)
    have f₀ : MapsTo u A (A ×ˢ (univ : Set ℝ)) := fun y a => ⟨a, trivial⟩
    have f₀' : Continuous u := continuous_id.prodMk cG'
    refine push (c.comp f₀'.continuousOn f₀) (m.comp f₀) p ?_ t₀
    intro y t
    by_cases b : y ∈ W
    · have V' := uL ⟨h b, t⟩
      exact .inr ⟨r ⟨V', D (m₀ t)⟩, r ⟨V', D (mG' t)⟩⟩
    · left
      filter_upwards [e.isOpen_compl.mem_nhds b] with y b
      have i : ρ y = 0 := z fun y' => b (interior_subset y')
      change H (y, _) = H (y, G' y)
      simp [G', i]
  · unfold G'
    rcases emp with a|a
    · rw [show ρ y = 1 from z' a];simp
    · rw [a, ← add_mul, sub_add_cancel, one_mul]

theorem along_homotopy (F : FrameSystem R G)
    (c : ContinuousOn H (A ×ˢ (univ : Set ℝ)))
    (m : MapsTo H (A ×ˢ (univ : Set ℝ)) R) (k : IsCompact A)
    {r s : ℝ} (i : F.TrivialAlong (fun x => H (x, r)) A) :
    F.TrivialAlong (fun x => H (x, s)) A := by
  let L : Set ℝ := { y | F.TrivialAlong (fun x => H (x,y)) A }
  have h (v : ℝ) : ∀ᶠ t in 𝓝 v, (t ∈ L ↔ v ∈ L) := by
    have z : TransportsLocally F A H v A :=
      k.induction_on (p := TransportsLocally F A H v) transportsLocally_empty (fun _ _ i h => h.mono i)
        (fun _ _ => TransportsLocally.union) (transportsLocally_local c m)
    obtain ⟨J, j, d⟩ := z
    obtain ⟨a, b, u, w⟩ := mem_nhds_iff_exists_Ioo_subset.mp j
    have near {t s} (p : t ∈ Ioo a b) (q : s ∈ Ioo a b)
        (e : t ∈ L) : s ∈ L := by
      obtain ⟨g, -, -, t', i⟩ := d _ w (convex_Ioo _ _) (fun _ => t) (fun _ => s)
        continuous_const (fun _ _ => p) e continuous_const (fun _ _ => q)
      exact t'.congr (g := fun x => H (x, s)) (fun x y =>
        congrArg (fun v => H (x, v)) (i x (.inl y)))
    exact (eventually_mem_set.mpr (Ioo_mem_nhds u.1 u.2)).mono
      fun _ g => ⟨near g u, near u g⟩
  have e : IsClopen L := by
    constructor;rotate_left
    · exact isOpen_iff_mem_nhds.mpr fun _ a =>
        (h _).mono fun _ b => b.mpr a
    · exact isOpen_compl_iff.mp <| isOpen_iff_mem_nhds.mpr fun _ a =>
        (h _).mono fun _ b j => a (b.mp j)
  exact eq_univ_iff_forall.mp (e.eq_univ ⟨r, i⟩) s

end FrameSystem

end

end OAI.Topology.LocalSections
