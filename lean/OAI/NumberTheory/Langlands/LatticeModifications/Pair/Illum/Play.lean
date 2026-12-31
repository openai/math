module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Crossfade

/-! # Rewind with full spectator naturality -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Filter Pocket Socket Recast Reel

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C] {x : Player (unit d r) C.triCat.ac}
    {K : BUP U (fun _ => C)}

variable (m : Reel x K) {z : Recast F} {a : Eyeline x}

variable {B : Ac.{0}} {G : AF H B} {W : Active G} {T₀ : Store.{0}}
    {D₀ : Stored T₀ W} {R : T₀.Region}
    (s : Socket D₀ R d r)

def Croons : Prop :=
  ∀ u : Yearwords (I := I) D₀ R, m.Speaks (s.yearly u) (fun i => s.yearly (fun _ => u i))

omit [Abel E] [Measured E] in
lemma soundly {D : Ac.{0}} {middle : D} (q : Crossfade x K middle)
    {p} (h : q.Sound s p) :
    Croons q.showtime s :=
  fun u => q.speaks _ _ _ (h.enter u) (h.exit (fun i _ => u i))

variable {v w : world U H}

def Sings (e : m.Riser v) : Prop :=
  ∀ f : Mouths D₀ R (tUnit _) v,
    m.acc.map (x.col (s.port _ _ f)) ≫ₐ e.hom =
      m.anchor.hom ≫ₐ m.dub.map m.naked (m.useRow v) (fun i => x.col (s.face _ _ f i))

omit [Serre.Available] in
lemma col_expand {P C : Ac.{0}} {u v : P} (x : Player u C)
    (f : Mor u v)
    {n} (r : Fin n → Mor v u) (c : Fin n → Mor u v)
    (h : ∑ j, (r j ≫ₐ c j) = aid _) :
    x.col f = ∑ j, (x.play (f ≫ₐ r j) ≫ₐ x.col (c j)) := by
  simp only [← x.play_col, Mor.seq_assoc, ← x.col_sum, ← Mor.seq_sum, h, Mor.seq_aid]

lemma cpu {k : z.Teeth d r v} {e : m.Riser v}
    (align : m.Aligned k e)
    (g : Mor (unit d r) (passive d r v))
    (p : ∀ i, Mor (unit d r) (row d r v i))
    (h : ∀ j, m.Speaks (g ≫ₐ k.inMap j) (fun i => p i ≫ₐ k.inRow i j)) :
    m.acc.map (x.col g) ≫ₐ e.hom =
      m.anchor.hom ≫ₐ m.dub.map m.naked (m.useRow v) (fun i => x.col (p i)) := by
  rw [col_expand x g _ _ k.total,m.acc.map_sum,Mor.sum_seq]
  simp_rw [m.acc.map_seq,Mor.seq_assoc,(align _)]
  unfold Reel.Speaks at h
  simp_rw [← Mor.seq_assoc _ m.anchor.hom,h,Mor.seq_assoc]
  simp_rw [← Mor.seq_sum,m.dub.seq,m.dub.sum]
  exact congrArg (m.anchor.hom ≫ₐ ·) (m.dub.cong _ _ (k.totalRow.mono fun i hi =>
    (col_expand x (p i) _ _ hi).symm))

lemma pitch (seat : s.Seated z) (b : Blocks D₀ R v) (h : Croons m s) :
    ∃ e, m.Aligned (s.teeth z seat b) e ∧ Sings m s e := by
  have play (f : Mouths D₀ R (tUnit _) v) j :
      m.Speaks (s.port _ _ f ≫ₐ s.port _ _ (b.read j))
        (fun i => s.face _ _ f i ≫ₐ s.face _ _ (b.read j) i) := by
    simp only [face,s.seq]
    exact h (fun i => f i ≫ₐ b.read j i)
  have t : m.Tuned (s.teeth z seat b) :=
    fun j j' => play (b.run j) j'
  obtain ⟨e,he⟩ := m.rise t
  exact ⟨e,he,fun f => cpu m he _ _ (play f)⟩

omit [Abel E] [Measured E] in
lemma pitch_natural {e : m.Riser v} {g : m.Riser w}
    (v' : Sings m s e) (w' : Sings m s g)
    (b : Blocks D₀ R v) (f : Mouths D₀ R v w) :
    m.acc.map (x.act.map (s.port _ _ f)) ≫ₐ g.hom =
      e.hom ≫ₐ m.dub.map (m.useRow v) (m.useRow w)
        (fun i => x.act.map (s.face _ _ f i)) := by
  have col {v w} (p : Mouths D₀ R (tUnit _) v) (f : Mouths D₀ R v w) :
      x.col (s.port _ _ p) ≫ₐ x.act.map (s.port _ _ f) =
        x.col (s.port (tUnit _) w (fun i => p i ≫ₐ f i)) := by
    rw [Player.col,Mor.seq_assoc,← x.act.map_seq,s.seq]
    rfl
  apply ((x.keys (s.teethKeys b)).map m.acc).ext
  intro j
  change m.acc.map (x.col (s.port _ _ (b.run j))) ≫ₐ _ = _
  erw [← Mor.seq_assoc,← m.acc.map_seq,col,w' _,← Mor.seq_assoc _ e.hom,v' (b.run j),
    Mor.seq_assoc,m.dub.seq]
  exact congrArg (m.anchor.hom ≫ₐ ·) (m.dub.cong _ _ (Eventually.of_forall fun i =>
    (col (v := diagonal U (v.rep i)) (w := diagonal U (w.rep i))
      (fun _ => b.run j i) (fun _ => f i)).symm))

open Flash

/-- Tail of `Flash.reads`, using the aligned riser as parameter. -/
lemma reads_at {k : z.Teeth d r v} {e : m.Riser v} (he : m.Aligned k e)
    (leg : z.Legal r) (t : Flash m z a) (u : t.Upright) {p} (h : t.Directs p) :
    (t.scene e).hom = (z.push (a.wire ⊗ₒ v)).hom ≫ₐ t.edited p v := by
  apply (((spool d r a.wire).keys k.toKeys).map z.loc).ext
  intro j
  have square := (z.source d r a.wire).central_col (target d r a.wire)
    (z.ok_src d r _ v) (ok_tgt d r (leg.amp _) v) leg.bank
    k.inRow k.outRow k.totalRow p (t.central _ u h) (fun i => k.outRow i j)
  erw [t.scene_col he j, ← Mor.seq_assoc _ (z.push _).hom, k.compares j,
    t.edited_eq leg v]
  conv_rhs =>
    erw [Mor.seq_assoc, ← Mor.seq_assoc ((z.source d r a.wire).col _ _),
      square, Mor.seq_assoc, t.side_col leg]
  erw [h, Mor.seq_assoc (z.push _).hom, Mor.seq_assoc (raw _)]
  rfl


omit [Abel E] [Measured E] in
lemma sing_unit {e : m.Riser (tUnit _)} (h : Sings m s e) :
    m.acc.map x.stop.inv ≫ₐ e.hom =
      m.anchor.hom ≫ₐ m.dub.map m.naked (m.useRow (tUnit _)) (fun _ => x.stop.inv) := by
  have col (g) (h : g = aid (unit d r)) : x.col g = x.stop.inv := by
    rw [h, Player.col, AF.map_aid, Mor.seq_aid]
  have y := h (fun _ => aid _)
  rw [col _ (s.aid _)] at y
  exact y.trans (congrArg (_ ≫ₐ ·)
    (m.dub.cong _ _ (Eventually.of_forall fun _ => col _ (s.aid _))))


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
