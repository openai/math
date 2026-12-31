module

public import OAI.NumberTheory.Langlands.LatticeModifications.Soot.Gram
import OAI.CategoryTheory.Langlands.TensorInterchange
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Literal trace criterion

It suffices to identify a local alignment condition in the packed
coordinates. Also after applying an additive functor.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
open Dust

namespace Gram

open CategoryTheory.Langlands

variable {α : Type} [DecidableEq α] {d : Finset α → ℕ+}
variable {N : Ac.{0}} [Tensor N] {M : Ac.{0}} {Z : M}

omit [Tensor N] in
public theorem proj_ext (F : AF N M) {ι : Type} [Finite ι] {X : ι → N}
    {f g : Mor Z (F (bipro X))}
    (h : ∀ i, f ≫ₐ F.map (bipro.proj X i) = g ≫ₐ F.map (bipro.proj X i)) : f = g := by
  apply (F.biproIso X).hom_isIso.cancel_right.mp
  exact bipro.ext_in (fun i => by simp only [Mor.seq_assoc, F.biproIso_hom_proj, h i])

section
variable {m : Mill N α} (g : Gram m d) (F : AF N M) (c : Cell α)

/-- Expose channel entries, including dummies. -/
@[expose] public def unwrap (f : Mor Z (F (m.cell c).col)) (b : Bits c.G) (x : Dot d) :
    Mor Z (F (g.term c.A c.G)) :=
  f ≫ₐ F.map (bipro.proj _ b) ≫ₐ F.map (g.focus c.A c.G x)

lemma fill (h : Covers c.G (g.proj c.G)) (z : Bits c.G → Dot d → Mor Z (F (g.term c.A c.G)))
    (r : ∀ b, Reads c.G (z b)) :
    ∃ f, g.unwrap F c f = z := by
  choose w p using fun b => h.lift ((tLeft (m.b.v c.A)).seq F) _ (r b)
  refine ⟨bipro.lift w ≫ₐ (F.biproIso _).inv, ?_⟩
  funext b x
  erw [unwrap, Mor.seq_assoc, F.biproIso_inv_proj_seq, bipro.lift_proj_seq]
  exact p b x

lemma unwrap_inj (h : Covers c.G (g.proj c.G)) {f t : Mor Z (F (m.cell c).col)}
    (e : g.unwrap F c f = g.unwrap F c t) : f = t := by
  apply proj_ext
  intro b
  apply h.ext ((tLeft (m.b.v c.A)).seq F)
  intro x
  erw [Mor.seq_assoc, Mor.seq_assoc]
  exact congrFun (congrFun e b) x

@[expose] public def entry (j) (k : Option (Fin (d j))) :
    Mor (F (g.term c.A c.G)) (F (g.term (c.A ∪ j) c.G)) := F.map (g.emit c j k)

/-- Literal solutions after applying F to the degree-zero and degree-one rows. -/
public abbrev After {Z : M} (y : Hue d → Mor Z (F (g.term c.A c.G))) : Prop :=
  Raster.Kernel (g.entry F c) c.G y

end

variable {w : Weave N α} (g : Gram w.toMill d)

variable (F : AF N M)

/-- Strictness statement after evaluation. -/
public structure Observed (B : Finset α) : Prop where
  solve {c : Cell α} : c.Fits B → ∀ {Z} (f : Mor Z (F (w.v c))),
    g.After F c (fun t => f ≫ₐ F.map (g.coeff c t))
  factor {c : Cell α} : c.Fits B → ∀ {Z} (v : Hue d → Mor Z (F (g.term c.A c.G))),
    g.After F c v → ∃! f, ∀ t, f ≫ₐ F.map (g.coeff c t) = v t

omit [Tensor N] [DecidableEq α] in
lemma map_flip {G : Finset (Finset α)} (b : Bits G) {X Y : N} (f : Mor X Y) :
    F.map (Raster.flip b f) = Raster.flip b (F.map f) := by
  unfold Raster.flip
  split <;> simp

set_option backward.isDefEq.respectTransparency.types false in
lemma seq_coeff (c : Cell α) (f : Mor Z (F (w.v c))) :
    (fun t => f ≫ₐ F.map (g.coeff c t)) = Raster.frost (g.unwrap F c (f ≫ₐ F.map (w.inc c))) := by
  funext t
  simp only [coeff, Raster.frost, Weave.coord, map_flip, Raster.seq_flip,
    unwrap, F.map_seq, Mor.seq_assoc]
  rfl

variable {B : Finset α} (v : w.Valid B)
include v

lemma focus_mul {a b c : Cell α} (j : Join a b c) (h : c.Fits B) (x) :
    w.mul a b c ≫ₐ g.focus c.A c.G x =
      g.focus a.A a.G x ⊗ₐ g.focus b.A b.G x ≫ₐ g.mul a b c := by
  rw [Mill.mul, mul]
  unfold focus
  rw [Mor.seq_assoc, tMap_seq_tMap, Mor.seq_aid, raₐ% tInterchange_nat, tMap_seq_tMap,
    g.proj_mul v.toValid x j.dust h.grains]
  simp

lemma product {a b c : Cell α} (j : Join a b c) (h : c.Fits B) (t) :
    w.mult a b c ≫ₐ g.coeff c t = g.coeff a t ⊗ₐ g.coeff b t ≫ₐ g.mul a b c := by
  unfold coeff Raster.frost
  rw [Raster.seq_flip, raₐ% v.compat j h, Raster.res_bit _ j.dust.left,
    Raster.res_bit _ j.dust.right, g.focus_mul v j h,
    Raster.flip_tensor j.dust, Raster.flip_seq, raₐ% tMap_seq_tMap]

lemma base {A} (s : A ⊆ B) (t) :
    w.ordinary A ≫ₐ g.coeff ⟨A, ∅⟩ t =
      (tRUnit (w.b.v A)).inv ≫ₐ w.b.v A ◁ₐ g.book.unit := by
  have e (b : Bits (∅ : Finset (Finset α))) : w.ordinary A ≫ₐ w.coord ⟨A, ∅⟩ b =
      (tRUnit (w.b.v A)).inv ≫ₐ w.b.v A ◁ₐ w.r.book.unit := by
    erw [Weave.ordinary, Weave.coord, Mor.seq_assoc, raₐ% v.plain s, bipro.lift_proj]
  rw [coeff, Raster.frost, Raster.flip]
  rw [ite_eq_left (show Raster.low (Raster.bit ∅ t) % 2 = 0 by simp [Raster.low])]
  erw [raₐ% e, focus, ← wl_seq, g.proj_unit v.toValid]

public theorem observed
    (cover : ∀ {H}, H ⊆ B.powerset → Covers H (g.proj H))
    (align : ∀ {c : Cell α}, c.Fits B → ∀ {Z} (f : Mor Z (F (w.v c))),
      Raster.Aligned (g.entry F c) (g.unwrap F c (f ≫ₐ F.map (w.inc c))))
    (all : ∀ {c : Cell α}, c.Fits B → ∀ {Z} (f : Mor Z (F (w.cell c).col)),
      Raster.Aligned (g.entry F c) (g.unwrap F c f) →
      f ≫ₐ F.map (w.retract c) ≫ₐ F.map (w.inc c) = f) :
    g.Observed F B where
  solve h _ f := by rw [seq_coeff]; exact (align h f).frost
  factor {c} h _ y q := by
    have cvr := cover h.grains
    have a := Raster.Kernel.soot q
    obtain ⟨f, r⟩ := fill g F c cvr (Raster.soot y) (fun b => a.reads b)
    refine ⟨f ≫ₐ F.map (w.retract c), ?_, ?_⟩
    · apply congrFun
      rw [seq_coeff, Mor.seq_assoc, all h f (by rw [r]; exact a), r,
        Raster.frost_soot q.reads]
    · intro z e
      have u := (seq_coeff g F c z).symm.trans (funext e)
      have : z ≫ₐ F.map (w.inc c) = f := by
        apply unwrap_inj g F c cvr
        rw [r, ← u, (align h z).toClean.soot_frost]
      rw [← this, Mor.seq_assoc, ← F.map_seq, v.split h, F.map_aid, Mor.seq_aid]

public theorem traced
    (cover : ∀ {H}, H ⊆ B.powerset → Covers H (g.proj H))
    (o : g.Observed (AF.id N) B) :
    g.Traced B where
  covers := cover
  solve h _ f := o.solve h f
  factor h _ y q := o.factor h y q
  product := product g v
  base := base g v

end Gram

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
