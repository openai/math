module

public import OAI.NumberTheory.Langlands.Stock.Pull
public import OAI.NumberTheory.Langlands.TFun.Expansion
public import OAI.NumberTheory.Langlands.Stock.RankArmor
public import OAI.NumberTheory.Langlands.Stock.Tight

/-!
# Restricting tight stock

Pull along the fully faithful contract functor. The resulting stock
is sound and prepared, hence we can use the rank armor with these wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

set_option autoImplicit false

variable {N K : Ac} [Tensor N] [Tensor K] {S : Store}
  (W : Stock N S) (T : TFun K N)
  {X Y E : K}

theorem supports_pull_transport (f : W.arr (T X) (T Y)) (r : S.Region) :
    (W.pull T).stored.Supports r f ↔ W.stored.Supports r f := by
  constructor
  · intro h m n eq
    exact (W.pull_move T f m).symm.trans ((h eq).trans (W.pull_move T f n))
  · intro h m n eq
    exact (W.pull_move T f m).trans ((h eq).trans (W.pull_move T f n).symm)

private lemma supports_through {r : S.Region}
    {f : W.arr (T X ⊗ₒ T E) (T Y ⊗ₒ T E)} (h : W.stored.Supports r f)
    {g : (W.pull T).arr (X ⊗ₒ E) (Y ⊗ₒ E)}
    (eqn : f ≫ₐ W.F.map (T.mul Y E).hom = W.F.map (T.mul X E).hom ≫ₐ g) :
    (W.pull T).stored.Supports r g := by
  apply (W.supports_pull_transport T _ _).mpr
  have key : W.F.map (T.mul X E).inv ≫ₐ f ≫ₐ W.F.map (T.mul Y E).hom = g := by
    rw [eqn, ← Mor.seq_assoc, ← W.F.map_seq, IsoA.inv_hom, W.F.map_aid, Mor.aid_seq]
  rw [← key]
  exact (W.stored.supports_passive _ _).seq (h.seq (W.stored.supports_passive _ _))

theorem isHandle_pull_transport {r : S.Region}
    {f : W.arr (T E) (T E)} (h : W.stored.IsHandle r f) :
    (W.pull T).stored.IsHandle r f where
  supports := (W.supports_pull_transport T _ _).mpr h.supports
  invol := h.invol
  release g := by
    apply supports_through W T (h.release g)
    rw [Mor.seq_assoc, Mor.seq_assoc, W.pull_wl, raₐ% W.pull_wr, raₐ% W.pull_wl]

private def cell (e : IsoA (W.F (tUnit N)) (W.F (T E))) :
    IsoA ((W.pull T).F (tUnit K)) ((W.pull T).F E) :=
  (W.F.iso T.unit).symm.trans e

variable (e : IsoA (W.F (tUnit N)) (W.F (T E)))

private lemma cell_add_inv (X : K) :
    W.F.map (T.mul X E).hom ≫ₐ ((W.pull T).A.addIso (cell W T e) X).inv =
      (W.A.addIso e (T X)).inv := by
  change _ ≫ₐ (W.pull T).A.wl X (e.inv ≫ₐ W.F.map T.unit.hom) ≫ₐ
      W.F.map (T.map (tRUnit X).hom) = W.A.wl (T X) e.inv ≫ₐ W.F.map _
  rw [← raₐ% W.pull_wl, Active.wl_seq, Active.wl_passive, Mor.seq_assoc,
    ← W.F.map_seq, ← W.F.map_seq, T.runit]

private lemma cell_add_hom (X : K) :
    (W.A.addIso e (T X)).hom ≫ₐ W.F.map (T.mul X E).hom =
      ((W.pull T).A.addIso (cell W T e) X).hom := by
  refine ((W.pull T).A.addIso (cell W T e) X).inv_monic.cancel.mp ?_
  rw [Mor.seq_assoc]
  erw [cell_add_inv, IsoA.hom_inv, IsoA.hom_inv]

private lemma cell_open (f : W.arr (T X) (T Y)) :
    W.A.openR e f ≫ₐ W.F.map (T.mul Y E).hom =
      W.F.map (T.mul X E).hom ≫ₐ (W.pull T).A.openR (cell W T e) f := by
  rw [Active.openR, Active.openR, Mor.seq_assoc, Mor.seq_assoc,
    cell_add_hom]
  erw [raₐ% cell_add_inv]

private lemma cell_supports {r : S.Region} (h : W.stored.Supports r e.hom) :
    (W.pull T).stored.Supports r (cell W T e).hom :=
  (W.supports_pull_transport T _ _).mpr ((W.stored.supports_passive _ _).seq h)

private lemma cell_image (full : T.toAF.Full) (f : W.arr (T X) (T Y))
    (h : ∃ g, W.F.map g = W.A.openR e f) :
    ∃ g, (W.pull T).F.map g = (W.pull T).A.openR (cell W T e) f := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨k,hk⟩ := full ((T.mul X E).inv ≫ₐ g ≫ₐ (T.mul Y E).hom)
  refine ⟨k, ?_⟩
  change W.F.map (T.map k) = _
  rw [hk, W.F.map_seq, W.F.map_seq, hg, cell_open W T, ← Mor.seq_assoc, ← W.F.map_seq,
    IsoA.inv_hom, W.F.map_aid, Mor.aid_seq]

variable {W T}

theorem Tight.sound_contract [W.Sound] (h : W.Tight T) : (W.pull T.contract).Sound :=
  W.sound_pull _ fun r hr =>
    let ⟨X,hX⟩ := h.has_rank r hr
    ⟨T.expand X, hX⟩

theorem Tight.prepared_contract (h : W.Tight T) : (W.pull T.contract).Prepared where
  faithful := fun _ _ _ _ eq => T.contract_faithful (h.faithful eq)
  handles t ht := by
    obtain ⟨E,he,f,hf⟩ := h.handles t ht
    exact ⟨T.expand E, he, f, W.isHandle_pull_transport T.contract hf⟩
  spread {ι _ X Y} f {b} hb hf := by
    obtain ⟨E,u,he,hu,k⟩ := h.spread
      (X := fun i => T.contract (X i)) (Y := fun i => T.contract (Y i)) f hb
      (fun i => (W.supports_pull_transport T.contract (f i) b).mp (hf i))
    exact ⟨T.expand E, cell W T.contract u, he, cell_supports W T.contract u hu,
      fun i => cell_image W T.contract u T.contract_full _ (k i)⟩

end OAI.NumberTheory.Langlands.Stock

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N K : Ac} [Tensor N] [Tensor K] {S : Store}
  {W : Stock N S} {T : TFun K N} [QLinear K]

theorem TFun.qLinear_expansion (T : TFun K N) : QLinear T.Expansion where
  isIso_nsmul_aid X n h := by
    obtain ⟨Y,rfl⟩ := T.expand_bijective.surjective X
    have k : T.expand.map (n • aid Y) = n • T.expand.map (aid Y) :=
      map_nsmul (T.expand.mapHom _ _) _ _
    rw [← T.expand.map_aid, ← k]
    exact T.expand.map_isIso (QLinear.isIso_nsmul_aid Y n h)

/-- Singleton-view rank armor on the expanded wires. -/
@[instance_reducible]
def Stock.Tight.armor [W.Sound] (h : W.Tight T) : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Armor :=
  letI := T.qLinear_expansion
  letI := h.sound_contract
  (W.pull T.contract).armor h.prepared_contract

end OAI.NumberTheory.Langlands
