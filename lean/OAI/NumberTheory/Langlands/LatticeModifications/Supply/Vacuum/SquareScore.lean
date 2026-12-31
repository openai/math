module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.DustScore

/-!
# Coupling peels against a square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac

variable {N : Ac.{0}} [Tensor N] {F X : Badges} {H : Finset Badges}
  {d : Cell Badge} {c : Cost N} {w : Weave N Badge}

lemma cat_swapped {A i j : Badges} (e : Disjoint A i) (f : Disjoint i j) :
    CatWords (A ∪ j) i (A ∪ i ∪ j) :=
  ⟨disjoint_union_left.mpr ⟨e,f.symm⟩,by rw [union_assoc,union_comm j,←union_assoc]⟩

namespace Liftable
variable {i j : Badges} (h : Liftable F X H d) (k : Echo F c w)
include h k

lemma square_emit (m : i ∈ H) (n : j ∈ H) (f : Disjoint i j) (ne : i ≠ j) :
    let a := X ∪ d.A; let J := H ∪ d.G
    w.emit a (a ∪ i) J i false ≫ₐ w.emit _ (a ∪ i ∪ j) J j false =
    w.emit a (a ∪ j) J j false ≫ₐ w.emit _ (a ∪ i ∪ j) J i false :=
  k.commute ⟨h.apart _ m,rfl⟩ ⟨h.apart _ n,rfl⟩
    ⟨disjoint_union_left.mpr ⟨h.apart _ n,f⟩,rfl⟩ (cat_swapped (h.apart _ m) f)
    (h.edge m n f).fits.sub h.compat.sub (mem_union_left _ m) (mem_union_left _ n) ne _ _

lemma dust_emit (m : i ∈ H) (n : j ∈ d.G) (b : Bool) :
    let a := X ∪ d.A; let J := H ∪ d.G
    w.emit a (a ∪ i) J i false ≫ₐ w.emit _ (a ∪ i ∪ j) J j b =
    w.emit a (a ∪ j) J j b ≫ₐ w.emit _ (a ∪ i ∪ j) J i false :=
  k.commute ⟨h.apart _ m,rfl⟩ ⟨h.fits.apart n,rfl⟩ ⟨(h.vertex m).fits.apart n,rfl⟩
    (cat_swapped (h.apart _ m) (h.cross _ m _ n))
    (union_subset (h.vertex m).fits.sub (mem_powerset.mp (h.fits.grains n)))
    h.compat.sub (mem_union_left _ m) (mem_union_right _ n)
    (fun e => disjoint_left.mp h.grains (e ▸ m) n) _ _

end Liftable

section
variable {n : ℕ}

abbrev cubeBoard (X : Badges) (j : Fin n → Badges) (d : Cell Badge) :
    Scoreboard (Fin n) (Edge (Fin n)) where
  X v := X ∪ j v
  Y e := X ∪ j e.lo ∪ j e.hi
  X' v := X ∪ d.A ∪ j v
  Y' e := X ∪ d.A ∪ j e.lo ∪ j e.hi
  src := Edge.src
  inc e k := j (e.src (!k))
  idx _ _ := false

end

variable {n : ℕ} {j : Fin n → Badges}

lemma Liftable.cube (h : Liftable F X H d) (m : ∀ i, j i ∈ H)
    (a : Pairwise (Function.onFun Disjoint j)) :
    (cubeBoard X j d).Plays F d H where
  x _ := h.vertex (m _)
  y e := h.edge (m _) (m _) (a e.ne)
  cat e b := by
    cases b
    · exact ⟨disjoint_union_left.mpr ⟨h.dis_X (m _),a e.ne⟩,rfl⟩
    · exact cat_swapped (h.dis_X (m _)) (a e.ne)
  inc _ _ := m _

omit [Tensor N] in
lemma via_edge {V E : Type} [Fintype V] [Fintype E] (p : Problem N V E) (e : E)
    {A B Z : N}
    {a : Mor (p.X (p.src e false)) A} {b : Mor (p.X (p.src e true)) B}
    {f : Mor A Z} {g : Mor B Z} {q : Mor (p.Y e) Z}
    (h : a ≫ₐ f = p.leg e false ≫ₐ q) (k : b ≫ₐ g = p.leg e true ≫ₐ q) :
    Via p.d (((bipro.proj _ _) ≫ₐ a) ≫ₐ f - ((bipro.proj _ _) ≫ₐ b) ≫ₐ g) := by
  simpa only [Mor.sub_seq,Mor.seq_assoc,h,k] using (problem_via p e).seq q

omit [Tensor N] in
lemma via_pair {Z M L D A B : N} {t : Mor M L} {p : Mor M D}
    {a : Mor D A} {b : Mor D B} {f : Mor A Z} {g : Mor B Z} (h : a ≫ₐ f = b ≫ₐ g) :
    Via t ((p ≫ₐ a) ≫ₐ f - (p ≫ₐ b) ≫ₐ g) :=
  ⟨0,by simp [Mor.seq_assoc,h]⟩

lemma loss_cube (m : c.Meter) {A : N} (D : Type) [Fintype D] {B : Fin n → N}
    (f : ∀ i, Mor A (B i)) (i) :
    c.loss (bipro.lift fun i => bipro.lift fun v => bipro.proj (fun _ : D => A) v ≫ₐ f i)
      ≤ Fintype.card D * c.loss (f i) := by
  let h := bipro.lift fun i => bipro.lift fun v => bipro.proj (fun _ : D => A) v ≫ₐ f i
  have e : h ≫ₐ bipro.proj _ i = bipro.map (fun _ => f i) := by
    dsimp only [h]
    rw [bipro.lift_proj]
    exact bipro.ext_in fun _ => by rw [bipro.lift_proj,bipro.map_proj]
  calc
    _ ≤ c.loss (h ≫ₐ bipro.proj _ i) := sub_le_sub_left (m.cost_seq_l ..) _
    _ = _ := by rw [e,m.loss_map]; simp

lemma Echo.coupling (k : Echo F c w) (st : Stock F c w) : Coupling F w c where
  dust := k.dust st
  square {n j X d} h inj a u rank i := by
    let H := univ.image j
    have m (l) : j l ∈ H := mem_image_of_mem _ (mem_univ l)
    let J := H ∪ d.G
    let Y := X ∪ d.A
    let p := fieldProblem w d J Y
    let f (l) := w.emit Y (Y ∪ j l) J (j l) false
    let r (l) (s : Bits d.G) := bipro.proj (fun _ => w.term Y J) s ≫ₐ f l
    have bound := Scoreboard.coupled st k h.compat (h.cube m a) u rank p.d r
      (fun l e => via_edge p e (h.dust_emit k (m l) e.mates.mem false)
        (h.dust_emit k (m l) e.mates.mem true))
      (fun e => via_pair (h.square_emit k (m e.lo) (m e.hi) (a e.ne) (fun e' => e.ne (inj e'))))
    have err := loss_cube st.workshop.toMeter (Bits d.G) f i
    have eq : c.loss (f i) = c.loss (w.emit Y (Y ∪ j i) {j i} (j i) false) :=
      k.loss h.compat.sub (mem_union_left _ (m i)) _ _ _
    rw [eq] at err
    rw [gain, ←(k.speech h.compat).null h.start]
    rw [sub_add_eq_add_sub,sub_add_eq_add_sub,sub_add_eq_add_sub]
    exact sub_le_sub (bound.trans (add_le_add le_rfl err)) le_rfl


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
