module

public import OAI.NumberTheory.Langlands.LatticeModifications.TileFlag
public import OAI.NumberTheory.Langlands.Carpet
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Point
public import OAI.NumberTheory.Langlands.AG.Grass.API
public import OAI.NumberTheory.Langlands.RelativeLocal
import OAI.NumberTheory.Langlands.AG.MorphismsBasic

/-!
# From tile to carpet

Flags have two realizations: either as chains in the perfect tile,
or in the ordinary carpet. Here we identify the two on perfect rings,
giving a perfect equivalence from tile to carpet.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} (a : Mosaic w)
  {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]

variable (p k) in
/-- The carpet over the space of lattices. -/
abbrev rug := a.Carpet (latSpace.red p k n)

variable (p k) in
lemma loom_rug : GrassTower (a.loom (latSpace.red p k n)) a.dim :=
  a.tower_loom _ (latSpace.hasRank_red p k n)

section
variable [Grass.API]

omit [ZeroCast k p] [PerfectRing k p] in
lemma representable_tower {X Y : Space k} {f : X ⟶ Y} {d : ℕ} (h : GrassTower f d) :
    Representable f := by
  induction h with
  | iso _ _ => exact (OpenImm.of_isIso _).representable
  | grass _ _ => exact Grass.representable_π ..
  | comp _ _ i j => exact i.comp j

variable (p k) in
instance rug_zariski : Zariski (a.Carpet (latSpace.red p k n)) :=
  (representable_tower (a.loom_rug ..)).relZariski.dom

end

lemma tile_present (t : a.tile p k A) : ∃ L, ∃ F : a.LFlags L, F.tile = t :=
  ⟨latSpace.lattices _,exists_flags t (latSpace.pt_lattices _).symm⟩

private lemma thread_function :
    ∃ f : a.tile p k A → a.rug p k A,
      ∀ (L : Lats p n E A) (F : a.LFlags L), f F.tile =
        ⟨L.pt,fun b => latSpace.flags _ rfl (F b)⟩ := by
  have key (t : a.tile p k A) : ∃ z : a.rug p k A,
      ∀ (L : Lats p n E A) (F : a.LFlags L), F.tile = t → z =
        ⟨L.pt,fun b => latSpace.flags _ rfl (F b)⟩ := by
    obtain ⟨L,F,rfl⟩ := a.tile_present t
    refine ⟨⟨L.pt,fun b => latSpace.flags _ rfl (F b)⟩, ?_⟩
    intro M G e
    have el : L = M := Lats.pt_bijective.1 (by rw [← F.tile_base,e.symm,G.tile_base])
    subst el
    rw [LFlags.tile_injective e]
  choose f hf using key
  exact ⟨f,fun L F => hf _ _ _ rfl⟩

private def stitches (t : a.tile p k A) := a.thread_function.choose t

private lemma stitches_map (φ : A ⟶ B) (t : a.tile p k A) :
    a.stitches ((a.tile ..).map φ t) = (a.rug ..).map φ (a.stitches t) := by
  obtain ⟨L,F,rfl⟩ := a.tile_present t
  rw [F.tile_map]
  unfold stitches
  rw [a.thread_function.choose_spec,a.thread_function.choose_spec]
  symm
  refine ((a.carpetD _).map_eq _ _ _ ?_).mpr (funext fun b => ?_)

  · exact (Lats.pt_map φ L).symm
  · exact latSpace.map_flags _ φ (Lats.pt_map φ L).symm rfl rfl (F b)

variable [Finite E] [Grass.API]

variable (p k) in
lemma exists_thread : ∃ f : a.tile p k ⟶ a.rug p k,
    ∀ (R : CommAlgCat.{0} k) [PerfectRing R p] (L : Lats p n E R) (F : a.LFlags L),
      f.app F.tile = ⟨L.pt,fun b => latSpace.flags _ rfl (F b)⟩ := by
  refine ⟨PerfectLocal.lift p a.stitches (@stitches_map _ _ _ _ _ _ _ _ _ a),
    fun _ _ _ F => ?_⟩
  rw [PerfectLocal.lift_app _ _ (@stitches_map _ _ _ _ _ _ _ _ _ a)]
  exact a.thread_function.choose_spec _ F

variable (p k) in
def thread : a.tile p k ⟶ a.rug p k := (a.exists_thread ..).choose

lemma thread_app {L : Lats p n E A} {x : latSpace p k n E A}
    (F : a.LFlags L) (h : L.pt = x) :
    (a.thread p k).app F.tile =
      ⟨x,fun b => latSpace.flags _ h (F b)⟩ := by
  subst x
  exact (a.exists_thread ..).choose_spec _ _ _

variable (p k) in
lemma thread_base : a.thread p k ≫ a.loom _ = a.tileBase p k := by
  apply PerfectLocal.hom_ext p
  intro R _ t
  obtain ⟨L,F,rfl⟩ := a.tile_present t
  rw [comp_app,a.thread_app F rfl,F.tile_base]
  rfl

variable (p k) in
lemma thread_perfect : PerfectEquiv p (a.thread p k) := by
  intro R _
  constructor
  · intro s t e
    obtain ⟨L,F,rfl⟩ := a.tile_present s
    have ht : (a.tileBase p k).app t = L.pt := by
      rw [← F.tile_base,← a.thread_base p k]
      exact congrArg (a.loom _).app e.symm
    obtain ⟨G,rfl⟩ := exists_flags t ht
    rw [a.thread_app F rfl,a.thread_app G rfl] at e
    have h := sigma_mk_injective e
    exact congrArg LFlags.tile (funext fun b => (latSpace.flags ..).injective (congrFun h b))
  · rintro ⟨x,f⟩
    obtain ⟨L,rfl⟩ := Lats.pt_bijective.2 x
    let F : a.LFlags L := fun b => (latSpace.flags _ rfl).symm (f b)
    refine ⟨F.tile, ?_⟩
    rw [a.thread_app F rfl]
    exact congrArg (Sigma.mk _) (funext fun b => Equiv.apply_symm_apply ..)

variable (p k) in
lemma thread_iso : IsIso (perfection.homLift p (a.thread p k)) := by
  have : PerfectLocal p ((latSpace p k n E).perfection p) :=
    PerfectLocal.of_iso p (asIso (perfection.proj ..)).symm
  have := perfectLocal_perfection p (representable_tower (a.loom_rug p k))
  apply PerfectEquiv.isIso (p := p)
  refine PerfectEquiv.of_comp_right ?_ (.proj p _)
  simpa using a.thread_perfect p k

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic
