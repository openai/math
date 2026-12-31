module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart

/-!
# Restricting charts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

theorem ArrowEq.invIso {C : Ac} {X Y X' Y' : C}
    {e : IsoA X Y} {e' : IsoA X' Y'} (h : ArrowEq e.hom e'.hom) : ArrowEq e.inv e'.inv := by
  cases h.src; cases h.tgt; cases IsoA.ext h.eq; exact .rfl

namespace Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N]

namespace Mill.Agrees

variable {α : Type} [DecidableEq α] {m n : Mill K α} {B}
variable (h : Agrees B m n)

theorem mono {D} (h : Agrees B m n) (s : D ⊆ B) : Agrees D m n :=
  let p := Finset.powerset_mono.mpr s
  ⟨h.base.mono s, h.carrier.mono p, fun a => h.turn (a.trans p)⟩

include h

theorem term {A H} (a : A ⊆ B) (s : H ⊆ B.powerset) :
    m.term A H = n.term A H :=
  congrArg₂ _ (h.base.obj a) (h.carrier.obj s)

private theorem proj {j} (s : j ⊆ B) (k) : ArrowEq (m.proj j k) (n.proj j k) := by
  cases k <;> dsimp only [Mill.proj] <;> rw [h.base.obj s] <;> exact .rfl

theorem emit {A j E H} (c : CatWords A j E) (e : E ⊆ B)
    (s : H ⊆ B.powerset) (a : j ∈ H) (k) :
    ArrowEq (m.emit A E H j k) (n.emit A E H j k) :=
  let x := h.base.obj (c.left.trans e)
  let y := h.base.obj (c.right.trans e)
  let z := h.carrier.obj s
  let t := (h.turn s j a).seq ((h.proj (c.right.trans e) k).wr z)
  (t.wl x).seq ((ArrowEq.assoc x y z).invIso.seq ((h.base.mul c e).wr z))

omit h [Tensor K] in
private theorem problem_ext {V E : Type} {p q : Problem K V E}
    (x : ∀ i, p.X i = q.X i) (y : ∀ i, p.Y i = q.Y i) (s : p.src = q.src)
    (l : ∀ e k, ArrowEq (p.leg e k) (q.leg e k)) :
    p = q := by
  cases p; cases q
  dsimp only at *
  cases funext x; cases funext y; cases s
  cases funext fun e => funext fun k => (l e k).eq
  rfl

theorem cell {c : Cell α} (f : c.Fits B) : m.cell c = n.cell c :=
  let sub (e : Pair c.G) := Finset.union_subset f.sub
    (Finset.mem_powerset.mp (f.grains e.mates.mem))
  problem_ext (fun _ => h.term f.sub f.grains) (fun e => h.term (sub e) f.grains) rfl
    (fun e => h.emit ⟨f.apart e.mates.mem,rfl⟩ (sub e) f.grains e.mates.mem)

end Mill.Agrees

namespace Slice.Same

variable {C D : Ac} {X X' : C} {s : Slice X} {t : Slice X'}

theorem refl (s : Slice X) : Same s s := ⟨.rfl, .rfl⟩

theorem eq {t : Slice X} (h : Same s t) : s = t := by
  cases s; cases t; cases h
  rename_i d u; dsimp only at *
  cases d
  cases u
  rfl

theorem map (F : AF C D) (h : Same s t) : Same (s.map F) (t.map F) :=
  ⟨h.down.map F, h.up.map F⟩

theorem move (h : Same s t) {Y Y' : C} {e : IsoA X Y} {f : IsoA X' Y'}
    (k : ArrowEq e.hom f.hom) : Same (s.move e) (t.move f) :=
  ⟨k.invIso.seq h.down, h.up.seq k⟩

theorem wr [Tensor C] (h : Same s t) {Y Y'} (k : Y = Y') :
    Same (s.wr Y) (t.wr Y') :=
  ⟨h.down.wr k, h.up.wr k⟩

theorem bipros {ι : Type} [Finite ι] {X Y : ι → C}
    {s : ∀ i, Slice (X i)} {t : ∀ i, Slice (Y i)}
    (h : ∀ i, Same (s i) (t i)) : Same (Slice.bipros s) (Slice.bipros t) := by
  cases funext fun i => (h i).down.src
  cases funext fun i => (h i).eq
  exact refl _

end Slice.Same

namespace Chart.Agrees

variable {G : TFun K N} {m m' : Mill K Badge} {B : Badges} {g : Chart m G} {g' : Chart m' G}
variable (h : Agrees B g g')

include h

theorem map {P : Ac.{0}} [Tensor P] (F : TFun N P) :
    Agrees B (g.map F) (g'.map F) :=
  ⟨h.ambient, fun a => (h.base a).map F.toAF, fun f => (h.signed f).map F.toAF⟩

theorem drag {H : TFun K N} (η : G.TIso H) : Agrees B (g.drag η) (g'.drag η) := by
  have n {X Y : K} (e : X = Y) : ArrowEq (η.app X).hom (η.app Y).hom := by cases e; exact .rfl
  exact ⟨h.ambient, fun a => (h.base a).move (n (h.ambient.base.obj a)),
    fun f => (h.signed f).move (n (congrArg (fun p => Problem.col p) (h.ambient.cell f)))⟩

theorem term {A H} (a : A ⊆ B) (s : H ⊆ B.powerset) :
    Slice.Same (g.term A H) (g'.term A H) := by
  have x := h.ambient.base.obj a
  have y := h.ambient.carrier.obj s
  apply ((h.base a).wr (congrArg _ y)).move
  have p {U V U' V'} (u : U = U') (v : V = V') :
      ArrowEq (G.mul U V).hom (G.mul U' V').hom := by cases u; cases v; exact .rfl
  exact p x y

theorem terms {ι : Type} [Finite ι] {A : ι → Badges} {H}
    (a : ∀ i, A i ⊆ B) (s : H ⊆ B.powerset) :
    Slice.Same (g.terms H A) (g'.terms H A) := by
  apply (Slice.Same.bipros fun i => h.term (a i) s).move
  have p {X Y : ι → K} (e : X = Y) : ArrowEq (G.biproIso X).inv (G.biproIso Y).inv := by
    cases e
    exact .rfl
  exact p (funext fun i => h.ambient.term (a i) s)

theorem col {c : Cell Badge} (f : c.Fits B) : Slice.Same (g.col c) (g'.col c) :=
  h.terms (fun _ => f.sub) f.grains

theorem row {c : Cell Badge} (f : c.Fits B) : Slice.Same (g.row c) (g'.row c) :=
  h.terms (fun e : Pair c.G => Finset.union_subset f.sub
    (Finset.mem_powerset.mp (f.grains e.mates.mem))) f.grains

theorem book : Book.Agrees B g.book g'.book where
  obj a := (h.base a).down.tgt
  unit := (h.ambient.base.map G).unit.seq (h.base (Finset.empty_subset _)).down
  mul c e :=
    ((h.base (c.left.trans e)).up.tensor (h.base (c.right.trans e)).up).seq
      (((h.ambient.base.map G).mul c e).seq (h.base e).down)

theorem weave : Weave.Same B g.weave g'.weave :=
  ⟨h.book, h.ambient.carrier.map G,
    fun f => (h.signed f).up.seq (h.col f).down,
    fun f => (h.col f).up.seq (h.signed f).down⟩

end Chart.Agrees
end Dust
end OAI.NumberTheory.Langlands.LatticeModifications

