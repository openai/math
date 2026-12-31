module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Lens.Firm
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.Cocycle
public import OAI.NumberTheory.Langlands.Fpqc

/-! # Use the synchronous subgroupoid -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.OAI.NumberTheory.Langlands.Witt Hasse _root_.CategoryTheory

variable {p n : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n}

namespace Lens

variable {F : Lens p X n} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
  {a b : G.arr A}

lemma Sync.map (h : F.Sync s a) (f : A ⟶ B) :
    F.Sync s (G.arr.map f a) := by
  rw [Sync, s.map, G.src.naturality, G.tgt.naturality, ← F.map, ← F.map, ← map_turn, h]

lemma Sync.inv (h : F.Sync s a) : F.Sync s (G.inv.app a) := by
  rw [Sync, s.mat_inv, G.src_inv, G.tgt_inv, ← h, ← turn_mul, inv_mul_cancel, turn_id]

lemma Sync.comp (h : F.Sync s a) (i : F.Sync s b) (e) : F.Sync s (G.comp a b e) := by
  rw [Sync, s.comp, G.src_comp, G.tgt_comp, turn_mul, h, e, i]

variable (F s)

def inTime : OnPerfect p k where
  obj A _ := {a : G.arr A // F.Sync s a}
  map f a := ⟨_, a.property.map f⟩
  map_id _ := Subtype.ext (G.arr.map_id _)
  map_comp _ _ _ := Subtype.ext (G.arr.map_comp ..)

variable [PerfectRing k p]

/-- Groupoid of synchronous arrows. -/
def tempo : GD (X.onCore p) where
  arr := (F.inTime s).raw
  src := ⟨fun a => G.src.app a.val, fun f a => G.src.naturality (core.map p f) a.val⟩
  tgt := ⟨fun a => G.tgt.app a.val, fun f a => G.tgt.naturality (core.map p f) a.val⟩
  id := ⟨fun {_} x => ⟨_, sync_id (F := F) (s := s) x⟩,
    fun f x => Subtype.ext (G.id.naturality (core.map p f) x)⟩
  inv := ⟨fun a => ⟨_, a.property.inv⟩,
    fun f a => Subtype.ext (G.inv.naturality (core.map p f) a.val)⟩
  comp a b h := ⟨_, a.property.comp b.property h⟩
  map_comp f a b h := Subtype.ext (G.map_comp (core.map p f) a.val b.val h)
  src_id x := G.src_id x
  tgt_id x := G.tgt_id x
  src_inv a := G.src_inv a.val
  tgt_inv a := G.tgt_inv a.val
  src_comp a b h := G.src_comp a.val b.val h
  tgt_comp a b h := G.tgt_comp a.val b.val h
  id_comp x a h := Subtype.ext (G.id_comp x a.val h)
  comp_id a x h := Subtype.ext (G.comp_id a.val x h)
  comp_inv a h := Subtype.ext (G.comp_inv a.val h)
  inv_comp a h := Subtype.ext (G.inv_comp a.val h)
  assoc a b c h i := Subtype.ext (G.assoc a.val b.val c.val h i)

instance : PerfectLocal p (F.tempo s).arr :=
  inferInstanceAs (PerfectLocal p (F.inTime s).raw)

def forget : (F.tempo s).Map G (X.coreProj p) where
  arr :=
    (⟨fun a => a.val, fun _ _ => rfl⟩ : (F.tempo s).arr ⟶ G.arr.onCore p) ≫
      G.arr.coreProj p
  src _ := G.src.naturality ..
  tgt _ := G.tgt.naturality ..
  comp _ _ _ := G.map_comp ..

lemma tempo_strict : (F.pull (X.coreProj p)).Strict (s.pull (F.forget s)) := by
  intro _ _ a
  rw [sync_pull]
  exact a.property.map _

variable {F s}

lemma Sync.lift (h : F.Sync s a) : ∃ u, (F.forget s).arr.app u = a :=
  ⟨(F.inTime s).rawEquiv A ⟨a, h⟩,
    congrArg Subtype.val (((F.inTime s).rawEquiv A).symm_apply_apply ⟨a, h⟩)⟩

private lemma sec {Y : Space k} {f : Y ⟶ X} (h : ZarEquiv f) (M : QC X) :
    Function.Surjective (fun z : M.Sec => z.pull f) := by
  intro z
  have := h.pull_isEquivalence
  refine ⟨.ofHom ((QC.pull f).preimage z.hom), ?_⟩
  apply (QC.Sec.ofHomEquiv _).symm.injective
  change (QC.Sec.pull _ _).hom = z.hom
  erw [QC.Sec.hom_pull, QC.Sec.hom_ofHom, Functor.map_preimage]

variable (T : IntegralRelPic p k)
  [PerfectLocal p X] [PerfectLocal p G.arr]
  {M N : s.Lat} (near : M.Near N) {c : ℕ}

include near in
lemma multiple {P : ELine G} (e : P.cls = c • T.get M N)
    {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
    {f : Y ⟶ X} (u : H.Map G f) :
    (P.pull u).cls = c • T.get (M.pull u) (N.pull u) := by
  rw [← EPic.pull_cls, e, map_nsmul, T.pull near]

variable [IntegralRelPicAPI p k] [FlagAPI] [ProperDescent k]

lemma loose {D b : ℕ}
    (model : Hasse.Action.ModelAPI p k)
    (ok : F.Shows M N) (near : M.Near N)
    (hq : F.Margin M D b) (hn : 0 < n) (hc : 2*b < p^D) {σ : Sig b n}
    (op : IsOpen (F.locus M D σ)) (P : ELine G)
    (e : P.cls = (2*exponent (p^D) n) • T.get M N) :
    ∃ z : P.sheaf.val.Sec, z.nonvanishing = F.locus M D σ ∧
      ∀ ⦃A : CommAlgCat.{0} k⦄ [PerfectRing A p] ⦃a : G.arr A⦄
        ⦃x y : X A⦄ (h : G.Edge a x y), F.Sync s a →
        P.sheaf.act h (z.eval x) = z.eval y := by
  let u := F.forget s
  have hz : ZarEquiv (X.coreProj p) := PerfectLocal.zarEquiv
  have he := hq.locus_pull u σ
  obtain ⟨z', inv, nz⟩ :=
    ((F.tempo_strict s).firm T model (ok.pull u) (near.pull u) (hq.pull u) hn hc
      (he.symm ▸ op.preimage (continuous_ptMap _))).span (multiple T near e u)
  obtain ⟨z, rfl⟩ := sec hz P.sheaf.val z'
  refine ⟨z, ?_, ?_⟩
  · apply hz.surj.fpqc.pt.preimage_injective
    rw [← z.nonvanishing_pull P.isLine.isBundle]
    exact nz.trans he
  · intro A _ a x y h sync
    obtain ⟨a, rfl⟩ := sync.lift
    have hx := h.src.symm.trans (u.src a)
    have hy := h.tgt.symm.trans (u.tgt a)
    subst x y
    exact inv (a := a) ⟨rfl, rfl⟩

end Lens
end OAI.NumberTheory.Langlands.LatticeModifications.Meed
