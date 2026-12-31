module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Display

/-!
# Displayed residue casts

Independence of intervening display when redisplayed values are of admissible
growth; splittings of reads. All arrow equations hold directly on the row plan,
i.e. as approximate-map equations modulo small errors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open NumberField
open scoped Ac

variable {K L M : GField}

namespace Port

lemma approx_reps (a : Port K) (b : Port L)
    {g : (j : ℕ) → a.cell j → b.cell j} (hg : scale.TinyDefect g) :
    a.rep.Reps b.rep (a.approx b g) g := by
  rw [approx, dite_eq_left hg]
  exact a.rep.reps_approx b.rep g hg

/-- An arrow is dual to an approximate map represented by the given functions. -/
def Models (a : Port K) (b : Port L) (u : Mor b.row a.row)
    (g : (j : ℕ) → a.cell j → b.cell j) : Prop :=
  ∃ f : ALab.Approx plan.N a.label b.label,
    a.rep.Reps b.rep f g ∧ plan.dual a.row b.row f = u

variable {a : Port K} {b : Port L} {c : Port M}
variable {u v : Mor b.row a.row} {g g' : (j : ℕ) → a.cell j → b.cell j}

lemma Models.id (a : Port K) : a.Models a (aid a.row) (fun _ x => x) :=
  ⟨.id _ _, fun _ => rfl, rfl⟩

lemma Models.comp {v : Mor c.row b.row} {h}
    (hu : a.Models b u g) (hv : b.Models c v h) :
    a.Models c (v ≫ₐ u) (fun j x => h j (g j x)) := by
  obtain ⟨f, hf, rfl⟩ := hu
  obtain ⟨f', hf', rfl⟩ := hv
  exact ⟨f'.comp f, hf'.comp hf, plan.dual_comp (X := a.row) (Y := b.row) (Z := c.row) f' f⟩

lemma Models.eq_of_tiny (hu : a.Models b u g) (hv : a.Models b v g')
    (ht : scale.Tiny (fun j => Set.range (fun x => g j x - g' j x))) :
    u = v := by
  obtain ⟨f, hf, rfl⟩ := hu
  obtain ⟨f', hf', rfl⟩ := hv
  exact plan.dual_eq.mpr ((hf.sub hf').small_iff.mpr ht)

lemma Models.eq_of (hu : a.Models b u g) (hv : a.Models b v g')
    (he : ∀ j x, g j x = g' j x) :
    u = v := by
  apply hu.eq_of_tiny hv
  simp_rw [he, sub_self, Set.range_const]
  exact scale.tiny_subsingleton _

/-- Arrow induced by cell homomorphisms. -/
def move (a : Port K) (b : Port L) (g : (j : ℕ) → a.cell j →+ b.cell j) :
    Mor b.row a.row :=
  plan.exact a.row b.row (a.rep.hom b.rep g)

lemma models_move (a : Port K) (b : Port L) (g : (j : ℕ) → a.cell j →+ b.cell j) :
    a.Models b (a.move b g) (fun j => g j) :=
  ⟨.exact _ _, a.rep.reps_hom b.rep g, rfl⟩


namespace Display

/-- The additive defect is tiny even after arbitrary postcomposition. -/
lemma tiny_defect_after (d : a.Display) {Y : ℕ → Type}
    (g : (j : ℕ) → 𝓞 K → Y j) :
    scale.Tiny (fun j => Set.range (fun p : a.cell j × a.cell j =>
      g j (d.val j (p.1 + p.2) - d.val j p.1 - d.val j p.2))) := by
  refine a.tiny_after
    (((d.growth.pre (fun j (p : a.cell j × a.cell j) => p.1 + p.2)).sub
      (d.growth.pre (fun _ p => p.1))).sub (d.growth.pre (fun _ p => p.2)))
    (fun j p => ?_) g (fun _ _ => rfl)
  simp [d.red]

lemma tinyDefect (d : a.Display) : scale.TinyDefect d.val :=
  d.tiny_defect_after (fun _ x => x)

/-- Redisplaying values of admissible growth has tiny error. -/
lemma tiny_redisplay (d : a.Display) {X Y : ℕ → Type} [∀ j, Nonempty (X j)]
    {f : (j : ℕ) → X j → 𝓞 K} (hf : Growth f a.width) (g : (j : ℕ) → 𝓞 K → Y j)
    {h : (j : ℕ) → X j → Y j}
    (he : ∀ j x, g j (d.val j (a.red j (f j x)) - f j x) = h j x) :
    scale.Tiny (fun j => Set.range (h j)) :=
  a.tiny_after ((d.growth.pre (fun j x => a.red j (f j x))).sub hf)
    (fun j x => by rw [map_sub, d.red, sub_self]) g he

lemma tinyDefect_map (d : a.Display) {Y : ℕ → Type} [∀ j, AddCommGroup (Y j)]
    (g : (j : ℕ) → 𝓞 K →+ Y j) :
    scale.TinyDefect (fun j x => g j (d.val j x)) := by
  simpa only [LabScale.TinyDefect, map_sub] using d.tiny_defect_after (fun j => g j)

variable (d : a.Display) (b : Port K) (z : ℕ → 𝓞 K)

/-- Displayed scalar residue read. -/
def read : ALab.Approx plan.N a.label b.label :=
  a.approx b (fun j x => b.red j (z j * d.val j x))

def arrow : Mor b.row a.row :=
  plan.dual a.row b.row (d.read b z)

lemma read_reps :
    a.rep.Reps b.rep (d.read b z) (fun j x => b.red j (z j * d.val j x)) :=
  a.approx_reps b (d.tinyDefect_map (fun j =>
    (b.red j).toAddMonoidHom.comp (AddMonoidHom.mulLeft (z j))))

lemma models :
    a.Models b (d.arrow b z) (fun j x => b.red j (z j * d.val j x)) :=
  ⟨_, d.read_reps b z, rfl⟩

lemma arrow_id : d.arrow a 1 = aid a.row :=
  (d.models a _).eq_of (Models.id _) (fun j x => by simp [d.red])

lemma comp {b : Port K} (e : b.Display) (c : Port K) (w : ℕ → 𝓞 K)
    (h : Growth (fun j x => z j * d.val j x) b.width) :
    e.arrow c w ≫ₐ d.arrow b z = d.arrow c (w * z) := by
  apply ((d.models b z).comp (e.models c w)).eq_of_tiny (d.models c _)
  refine e.tiny_redisplay h (fun j x => c.red j (w j * x)) (fun j x => ?_)
  rw [mul_sub, map_sub, Pi.mul_apply, mul_assoc]

lemma comp_one {b : Port K} (e : b.Display) (c : Port K) (w : ℕ → 𝓞 K)
    (h : a.width ≤ b.width) :
    e.arrow c w ≫ₐ d.arrow b 1 = d.arrow c w := by
  rw [d.comp 1 e c w, mul_one]
  simp only [Pi.one_apply, one_mul]
  exact d.growth.mono h

lemma comp_one_id {b : Port K} (e : b.Display) (h : a.width ≤ b.width) :
    e.arrow a 1 ≫ₐ d.arrow b 1 = aid a.row := by
  rw [d.comp_one e a _ h, d.arrow_id]

lemma independent (e : a.Display) :
    d.arrow b z = e.arrow b z := by
  simpa [arrow_id] using e.comp_one d b z le_rfl

end Display
end Port

variable (K) (p : Nat.Primes) (D : ℝ)

lemma literal_tinyDefect : scale.TinyDefect (literal K p D) :=
  (tileDisplay K p D).tinyDefect

lemma castRead_reps (b : Port K) (z : ℕ → 𝓞 K) :
    (tile K p D).rep.Reps b.rep (castRead K p D b z)
      (fun j x => b.red j (z j * literal K p D j x)) :=
  (tileDisplay K p D).read_reps b z

lemma models_castDual (b : Port K) (z : ℕ → 𝓞 K) :
    (tile K p D).Models b (castDual K p D b z)
      (fun j x => b.red j (z j * literal K p D j x)) :=
  (tileDisplay K p D).models b z

lemma models_residue (b : Port K) :
    (tile K p D).Models b (residue K p D b)
      (fun j x => b.red j (literal K p D j x)) := by
  simpa only [residue, one_mul] using models_castDual K p D b (fun _ => 1)

lemma residue_self : residue K p D (tile K p D) = aid _ :=
  (tileDisplay K p D).arrow_id

lemma residue_retraction (b : Port K) (h : b.width ≤ max D 0) :
    ∃ g, residue K p D b ≫ₐ g = aid _ := by
  obtain ⟨d⟩ := b.has_display
  exact ⟨d.arrow _ 1, d.comp_one_id (tileDisplay K p D) (by rwa [tile_width])⟩

lemma residue_section (b : Port K) (h : max D 0 ≤ b.width) :
    ∃ g, g ≫ₐ residue K p D b = aid _ := by
  obtain ⟨d⟩ := b.has_display
  exact ⟨d.arrow _ 1, (tileDisplay K p D).comp_one_id d (by rwa [tile_width])⟩

lemma move_residue (a b : Port K) (g : (j : ℕ) → a.cell j →+ b.cell j)
    (z : ℕ → 𝓞 K) (h : ∀ j x, g j (a.red j x) = b.red j (z j * x)) :
    a.move b g ≫ₐ residue K p D a = castDual K p D b z :=
  ((models_residue ..).comp (a.models_move b g)).eq_of (models_castDual ..)
    (fun j _ => h j _)

lemma move_residue_one (a b : Port K) (g : (j : ℕ) → a.cell j →+ b.cell j)
    (h : ∀ j x, g j (a.red j x) = b.red j x) :
    a.move b g ≫ₐ residue K p D a = residue K p D b :=
  ((models_residue ..).comp (a.models_move b g)).eq_of (models_residue ..)
    (fun j _ => h j _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
