module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.Scans
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Straight
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers

/-!
# Board-to-board and prefix-to-prefix glistening comparisons
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter

variable {I : Type} {M : Machine I}

open Cube
open scoped Ac

variable {v : Viewer M} {U : UFrame I} {a b : Batch M.N}

/-- Glistening is automatic along isos. -/
lemma glistens_iso {f : MX M a b} {g} (h : f.seq g = MX.id _ _)
    (k : g.seq f = MX.id _ _) : Glistens U v f := by
  have iso i : (v.map f i).IsIso :=
    ⟨v.map g i,by rw [← v.map_seq,h,v.map_id],by rw [← v.map_seq,k,v.map_id]⟩
  constructor
  · refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
    dsimp only
    rw [Mor.monic_iff_ker.mp (iso i).monic]
    exact ((len _).sb_bot _).symm
  · refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
    dsimp only
    rw [Mor.epic_iff_range.mp (iso i).epic]
    symm
    simpa using (len _).sb_add_quot (⊤ : Sb (v.obj b i))

variable {S : Stock M}

variable {n : ℕ} {X Y : Board M Idle n}

private lemma layer_iso {C : Ac} [Abel C]
    {x y : Vtx n → C}
    {f : ∀ i j, Edge i j → Mor (x i) (x j)} {g : ∀ i j, Edge i j → Mor (y i) (y j)}
    {a : ∀ i, Mor (x i) (y i)} (h : ∀ i, (a i).IsIso)
    (sq : ∀ i j e, a i ≫ₐ g i j e = f i j e ≫ₐ a j)
    (k) :
    LayerTest x f (fun _ => ⊤) (fun _ => ⊥) k ↔
    LayerTest y g (fun _ => ⊤) (fun _ => ⊥) k := by
  refine LayerTest.square_on (fun _ => True)
      (fun i _ => Sq.epi (a i) (h i).epic) ?_ ?_ ?_ k (fun _ _ _ => trivial)
  · intro i j _ _ e u v hx
    rw [Sq.epi_has] at hx ⊢
    rw [← hx,← Mor.seq_apply,← Mor.seq_apply,sq]
  · intro i _; rw [Sq.epi_pull,Mor.pull_top]
  · intro i _; rw [Sq.epi_pull,Mor.pull_bot,Mor.monic_iff_ker.mp (h i).monic]

namespace Stock

variable (S) [Serre.Available.{0}]

def ReadsBoard (X : Board M Idle n) :=
  (∀ i, S.Fit (X.obj i)) ∧ S.reader.Exact X

lemma see_same {p q : Sheet M.N Idle} {f g}
    (h : MX.Same S.U f g) : S.see p q f = S.see p q g :=
  see_eq (.same (by
    filter_upwards [h] with i a j
    rw [MX.sub_val,a,sub_self]; rfl))

lemma exact_reads
    {d : ∀ i, MX M (X.obj i).box (Y.obj i).box} (h : ∀ i, Glistens S.U S.v (d i))
    (nat : ∀ i j (e : Edge i j), ((d i).seq (Y.map e.le)).Same S.U ((X.map e.le).seq (d j))) :
    S.ReadsBoard X ↔ S.ReadsBoard Y := by
  have go (u : ∀ i, S.Fit (X.obj i)) (w : ∀ i, S.Fit (Y.obj i)) :
      S.reader.Exact X ↔ S.reader.Exact Y := by
    refine forall_congr' fun k => layer_iso (fun i => (h i).see (u i)) (fun i j e => ?_) _
    exact (see_comp (u _) (w _) (w _) _ _).trans ((see_same S (nat i j e)).trans
      (see_comp (u _) (u _) (w _) _ _).symm)
  constructor
  · rintro ⟨u,k⟩
    have w i := (h i).transfer.mp (u i)
    exact ⟨w,(go u w).mp k⟩
  · rintro ⟨w,k⟩
    have u i := (h i).transfer.mpr (w i)
    exact ⟨u,(go u w).mpr k⟩

lemma reads_rib (d : ∀ i, Rib (X.obj i).box (Y.obj i).box)
    (nat : ∀ i j (e : Edge i j),
      (d i).hom.seq (Y.map e.le) = (X.map e.le).seq (d j).hom) :
    S.ReadsBoard X ↔ S.ReadsBoard Y :=
  exact_reads S (fun i => glistens_iso (d i).hom_inv (d i).inv_hom)
    (fun i j e => by rw [nat i j e])

variable (X)

lemma reads_assoc (p q) :
    S.ReadsBoard (X.wl (p*q)) ↔ S.ReadsBoard ((X.wl q).wl p) :=
  reads_rib S (fun _ => Rib.assoc p.box q.box _) (fun _ _ _ => Rib.assoc_right _ _ _)

lemma reads_one :
    S.ReadsBoard (X.wl 1) ↔ S.ReadsBoard X :=
  reads_rib S (fun _ => Rib.left _) (fun _ _ _ => Rib.left_nat _)

variable {p q : Sheet M.N Idle} {r b : Region M}

/-- Cube arrows use one bank. -/
def RunsAt (U : UFrame I) (b : Region M) (X : Board M Idle n) :=
  ∀ i j e, (X.map (e : i ≤ j)).Uses U b

lemma reads_whisk {f : MX M p.box q.box}
    (u : RunsAt S.U b X) (v : f.Uses S.U r)
    (d : ∀ᶠ i in S.U.f, Disjoint (r i) (b i))
    (h : ∀ i, Glistens S.U S.v (f.wr (X.obj i).box)) :
    S.ReadsBoard (X.wl p) ↔ S.ReadsBoard (X.wl q) :=
  exact_reads S h (fun i j e => v.interchange (u i j e.le) d)

/-- Rebracket or braid the prefix itself, independently of the cube. -/
lemma reads_prefix (d : Rib p.box q.box) :
    S.ReadsBoard (X.wl p) ↔ S.ReadsBoard (X.wl q) := by
  have k : RunsAt S.U (fun i => ⊤) X := by
    intro i j e
    obtain ⟨_,_,t⟩ := MX.tiny (U := S.U) (X.map e)
    exact t.mono (.of_forall fun _ => le_top)
  apply reads_whisk S X k (r := fun _ => ⊥) d.uses_hom (.of_forall fun _ => disjoint_bot_left)
  intro i
  exact glistens_iso (g := d.inv.wr _) (by rw [← MX.wr_seq]; simp)
    (by rw [← MX.wr_seq]; simp)

omit [Serre.Available] in
lemma bank_board (h : BankZone U b) :
    ∃ r z, BankZone U r ∧ r ≤ b ∧
      (∀ᶠ i in U.f, Disjoint (r i) (z i)) ∧ RunsAt U z X := by
  obtain ⟨r,z,k,u,d,v⟩ := subbank h
    (fun w : {p : Vtx n × Vtx n // p.1 ≤ p.2} => X.map w.property)
  exact ⟨r,z,k,u,d,fun i j e => v ⟨(i,j),e⟩⟩

end Stock

/-! ### Sole padding changes neither fit nor exactness -/

section
variable {s : Station I} {x : Col → ℝ} {m : I → Marker}

lemma Twinkle.clean (h : Twinkle s x m b) : b.Clean s.U :=
  h.terms.mono fun _ k j => (k j).1

lemma Twinkle.rib (h : Twinkle s x m b) (d : Rib a b) : Twinkle s x m a where
  allowed := h.allowed.mono (.of_forall (use_sub d))
  slots := h.slots
  positive := h.positive
  mass := by rw [weight_rib d]; exact h.mass
  terms := by
    filter_upwards [h.terms] with i w j
    dsimp only
    rw [word,(d.val i).degree j]
    exact w _
  widths c ε e := by
    filter_upwards [h.widths c ε e] with i w j
    rw [word,(d.val i).degree j]
    exact w _

abbrev Shares (s : Station I) (a b : Batch M.N) :=
  ∃ x m, Twinkle s x m a ∧ Twinkle s x m b

private lemma text_clean (Y : I → Tokens) :
    (Batch.text M Y).Clean U := by
  unfold Batch.text
  exact .of_forall fun _ _ => by rw [Batch.word_term]; rfl

lemma fresh_unit : Fresh U (Batch.unit _) a := by
  unfold Fresh
  rw [Batch.use_unit]
  exact .of_forall fun _ => Finset.disjoint_empty_left _

lemma text_gl [FoilLaw] {t} {f : MX M (.unit _) (.text M t)}
    (d : Bare.Dock s v.lamp) (h : Foil s.U f)
    (p : Shares s a ((Batch.text M t).mul a)) :
    Glistens s.U v (f.wr a) := by
  obtain ⟨_,_,x,y⟩ := p
  exact (h.wr x.clean fresh_unit ((text_clean t).fresh x.clean y.clean)).glistens d
    (x.rib (Rib.left a)) y

private lemma entire : BankZone U (M := M) (fun _ => ⊤) :=
  .of_forall fun _ => Store.bank_top _

end

namespace Stock

variable (S X) [Serre.Available.{0}] [FoilLaw]

omit [Serre.Available] in
lemma fit_text (d : Bare.Dock S.s S.v.lamp) (p) (t : Term I Idle)
    (n : ∀ᶠ i in S.U.f, 0 ≤ (t.text i).width)
    (k : Shares S.s p.box (t.sheet M * p).box) :
    S.Fit p ↔ S.Fit (t.sheet M * p) := by
  obtain ⟨_,o,_⟩ := ore (fun i => (d.aboard.furnished i).supply) (U := S.U) entire t.text
  let e := Rib.left p.box
  exact (glistens_iso e.hom_inv e.inv_hom).transfer.symm.trans
    (text_gl d (o.foil n) k).transfer

theorem reads_text (d : Bare.Dock S.s S.v.lamp) (t : Term I Idle)
    (n : ∀ᶠ i in S.U.f, 0 ≤ (t.text i).width)
    (k : ∀ i, Shares S.s (X.obj i).box (t.sheet M * X.obj i).box) :
    S.ReadsBoard X ↔ S.ReadsBoard (X.wl (t.sheet M)) := by
  obtain ⟨_,_,b,_,disj,u⟩ := bank_board X (U := S.U) entire
  obtain ⟨_,o,v⟩ := ore (fun i => (d.aboard.furnished i).supply) b t.text
  exact (reads_one S X).symm.trans
    (reads_whisk S X u v disj (fun i => text_gl d (o.foil n) (k i)))

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
