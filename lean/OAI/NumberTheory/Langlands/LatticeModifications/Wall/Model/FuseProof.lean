module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Strict
import OAI.NumberTheory.Langlands.AG.Affine

/-! # Strict product theorem -/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}

namespace Model

open Crewed

variable {M N Z : Model O T} {n : Precision S}


private lemma carries {m} (l : Sway T n M.jobLift m)
    (h : ∃ a, Z.act.Equivariant M.act a ∧ a ≫ M.map = Z.map) :
    ∃ b, b ≫ M.map = (vane T n Z.jobLift m).dst := by
  obtain ⟨a,-,e⟩ := h
  obtain ⟨b,f⟩ := l
  refine ⟨sweep T n m (.refl O) rfl (Y := Z.jobLift) (Z := M.jobLift) e ≫ b, ?_⟩
  rw [Category.assoc]
  change b ≫ M.map = _ at f
  rw [f]
  exact sweep_rocked ..

private lemma loose_pair [ChartedAPI R.k] [LandAPI S]
    (x : Fused M N Z) (l : M.Loose n) (r : N.Loose n) (z : Z.Valid) :
    Z.Loose n := by
  obtain ⟨m,l,r⟩ := (l.steps.eventually.and r.steps.eventually).exists
  refine z.loose_of_steps ⟨m, x.universal _ (z.sway n m) ?_ (carries l x.left) (carries r x.right)⟩
  obtain ⟨_,o⟩ := sway_space T n m (Y := Z.jobLift) z.charted
  refine (z.dense.preimage o).mono ?_
  intro t
  simp only [generic,Layer.generic,Set.mem_preimage, ← ptMap_comp]
  change _ → ptMap ((vane T n Z.jobLift m).dst ≫ O.t) t ∈ _
  rw [vane_t]; exact id


private noncomputable abbrev pair (M N : Model O T) : Model O T :=
  N.comp (M.pull N.equivariant)

private lemma east (M N : Model O T) :
    (pair M N).act.Equivariant M.act (pb.fst ..) :=
  M.pull_equivariant N.equivariant

private lemma west (M N : Model O T) :
    (pair M N).act.Equivariant N.act (pb.snd ..) :=
  (M.pull N.equivariant).equivariant

private lemma prod_amp [AmpleAPI] (x : M.Polarized) (y : N.Polarized) :
    ∃ L : VLine (pair M N).param, RelAmple (pair M N).map L.line.val := by
  obtain ⟨L,l⟩ := x.ample
  obtain ⟨K,k⟩ := y.ample
  refine ⟨(K.pull (west M N).map (fun _ _ h => h)).mul (L.pull (east M N).map ?_), ?_⟩
  · intro A x hx
    change IsUnit ((O.param T).val (M.map.app x.val.1))
    rw [x.2]; exact hx
  · exact k.pb_mul l (pb.isPullback ..).flip


variable [ChartedAPI R.k] [LandAPI S]

private lemma fused (c : Charted (pair M N).space) :
    Fused M N (clink c) where
  left := ⟨_, (equivariant_ash c).trans (east M N), congrArg ((pair M N).ash.ι ≫ ·)
    (pb.condition M.map N.map)⟩
  right := ⟨_, (equivariant_ash c).trans (west M N), rfl⟩
  universal {X} h x d := by
    rintro ⟨a,e⟩ ⟨b,rfl⟩
    let g : X ⟶ (pair M N).space := pb.lift a b e
    have d : Dense (ptMap g ⁻¹' (pair M N).generic) := d.mono (by
      intro t; simp only [generic, Set.mem_preimage, ← ptMap_comp]
      exact id)
    exact ⟨(pair M N).ash.lift g (ash_mem g x d), rfl⟩

public theorem fuse [AmpleAPI] : Fuse O T n := by
  intro M N x y l r
  have c : Charted (pair M N).space := x.charted.pb y.charted y.layer.charted ..
  have z := valid_clink c x.layer ((x.proper.base (pb.isPullback ..)).comp y.proper)
    ((x.iso.base (pb.isPullback ..)).comp y.iso)
  obtain ⟨L,h⟩ := prod_amp x y
  refine ⟨_,⟨z, L.pull (equivariant_ash c).map (fun _ _ h => h), ?_⟩,
    loose_pair (fused c) l r z,fused c⟩
  exact h.pull (c.red_closed isClosed_closure).affine.quasiAffine

end Model
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
