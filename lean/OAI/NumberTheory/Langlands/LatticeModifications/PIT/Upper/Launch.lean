module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Packet
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Candidate
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
A local launch and its unit convoy both run. They agree term for term on tags
and tokens, are cubically isomorphic, and the latter is a candidate.
-/

lemma single_use (x : ∀ i, Atom (M.N i) Grade) :
    (show Batch M.N from fun i => .single (x i)).use = fun i => word (x i) := by
  funext i
  apply Finset.Subset.antisymm
  · exact Batch.use_subset _ _ fun _ => le_rfl
  · exact Batch.subset_use (fun j => .single (x j)) i ()

lemma single_weight (x : ∀ i, Atom (M.N i) Grade) (i) :
    weight M (fun j => .single (x j)) i = (M.bench i).rank (x i).aux := by
  change (∑ _ : Unit, _) = _
  simp
  rfl

def Apt (e : Edict M D ι) (t : Entry I D) :=
  Approaches e.st.U e.st.F t.year t.width

lemma Apt.multiple {t} (h : Apt e t) (n : ℕ) : Apt e (n • t) := by
  induction n with
  | zero => rw [zero_smul]; exact Approaches.const (e.st.F.supports_zero)
  | succ n ih => rw [succ_nsmul]; exact Approaches.add ih h

variable (l : Launch M D)

lemma use_launch (v) :
    (l.board.obj v).box.use = fun i => undeg ((l.q i).gain v) :=
  single_use _

lemma use_convoy (v) : (l.convoy.board.obj v).box.use = (l.board.obj v).box.use := by
  refine (single_use _).trans (Eq.trans ?_ (use_launch l v).symm)
  exact funext fun i => congrArg undeg (zero_add _)

lemma use_all (v i) : (l.board.obj v).box.use i ⊆ l.all i := by
  rw [use_launch]; exact fun _ h => Finset.mem_biUnion.mpr ⟨v,Finset.mem_univ v,h⟩

lemma tag_convoy (v) : (l.convoy.board.obj v).tag = (l.board.obj v).tag :=
  zero_add _

/-- Compact left unitor. -/
@[instance_reducible]
def unitor (v) : Rib (l.convoy.board.obj v).box (l.board.obj v).box :=
  fun _ => ⟨.refl _, fun _ => zero_add _, fun _ => tLUnit _⟩

lemma convoy_at {n} (c : Convoy M D n) {v w} (d : v ≤ w) (i j k) :
    ((c.board.map d).val i j).at k k =
      Ent.wl ((c.base.box i).term k) ((c.hop i k).walk j d) :=
  Mat.rows_same ..

lemma unitor_nat {v w} (d : v ≤ w) :
    (unitor l v).hom.seq (l.board.map d) = (l.convoy.board.map d).seq (unitor l w).hom := by
  refine MX.ext fun i j => ?_
  refine PktPerm.natural (g := (l.board.map d).val i j)
    (f := (l.convoy.board.map d).val i j) ((unitor l v).val i) ((unitor l w).val i) ?_
  rintro ⟨⟩ ⟨⟩
  let f := (l.board.map d).val i j
  let r := PktPerm.left ((l.board.obj w).box i)
  have E := congrArg (fun k => k.at ((),()) (r.reindex ((),()))) (PktPerm.left_nat f)
  rw [PktPerm.seq_hom_at, Mat.wl_same, PktPerm.hom, Mat.rows_seq_at] at E
  rw [convoy_at]
  exact E

lemma unitor_pass (b : e.Basic) (v) :
    e.loom.Pass (l.convoy.board.obj v) (l.board.obj v) (unitor l v) := by
  refine Loom.pass b.good (tag_convoy l v) ?_
  filter_upwards [b.good] with i g _ using g.left _

variable {l} (b : e.Basic) (h : l.Local e)
include h

lemma launch_ok (v) : e.program.ok (l.board.obj v) := by
  have u := h.usage.mono (.of_forall (use_all l v))
  refine e.ok_iff.mpr ⟨⟨Apt.multiple h.width _,u.toAllowed,?_⟩,u,1,?_⟩
  · filter_upwards [h.sound] with i s _ using s.2 v
  · filter_upwards [h.sound] with i s
    exact (Eq.trans (single_weight _ _) s.1.rank).le

open scoped Ac in
lemma convoy_ok (v) : e.program.ok (l.convoy.board.obj v) := by
  have u := h.usage.mono (.of_forall (use_all l v))
  rw [← use_convoy] at u
  refine e.ok_iff.mpr ⟨⟨?_,u.toAllowed,?_⟩,u,1,?_⟩
  · rw [tag_convoy]; exact Apt.multiple h.width _
  · filter_upwards [h.sound] with i s k
    dsimp only
    rw [tag_convoy, word, ((unitor l v).val i).degree k]
    exact s.2 v
  · filter_upwards [h.sound] with i s
    let x := fun j => ((l.convoy.board.obj v).box j).term ()
    refine (Eq.trans (single_weight x i) ?_).le
    change (M.bench i).rank (tUnit _ ⊗ₒ (l.q i).ped) = _
    simp [s.1.rank]

include b

lemma candidate : e.loom.Candidate l.convoy where
  ok := convoy_ok h
  motion m s := h.motion m (s.mono fun _ ⟨_,d⟩ => d.symm)
  sound := h.sound.mono fun _ s _ => s
  legal {v w} d := by
    rw [← MX.seq_id (l.convoy.board.map d), ← Rib.hom_inv (unitor l w), ← MX.assoc, ← unitor_nat]
    have c := Loom.legal b.good (unitor_pass l b v).1
    have c' := Loom.legal b.good (unitor_pass l b w).2
    exact ⟨(c.1.seq (h.support d)).seq c'.1, (c.2.seq b.good (h.guard d)).seq b.good c'.2⟩

lemma launch_runs : e.program.Runs l.board where
  ok := launch_ok h
  go {v w} d := by
    rw [← Rib.inv_hom_seq (unitor l v) (l.board.map d), unitor_nat]
    exact .seq (convoy_ok h v) (unitor_pass l b v).2
      (.seq (convoy_ok h w) ((candidate b h).runs.go d) (unitor_pass l b w).1)
  comm := {
    id v := by
      filter_upwards [h.sound] with i s j
      apply Mat.ext
      rintro ⟨⟩ ⟨⟩
      rw [MX.id_val, Mat.id_same]
      exact s.1.id ..
    seq d f := by
      filter_upwards [h.sound] with i s j
      apply Mat.ext
      rintro ⟨⟩ ⟨⟩
      rw [MX.seq_val, Mat.seq_at]
      change (∑ _ : Unit, _) = _
      rw [Fintype.sum_unique]
      exact s.1.seq ..
  }

def iso_convoy : (candidate b h).runs.cube ≅ (launch_runs b h).cube :=
  NatIso.ofComponents (fun v => (unitor_pass l b v).iso) fun {v w} d =>
    Program.arrow_square ((candidate b h).runs.go (Cube.le d)) ((launch_runs b h).go (Cube.le d))
      (unitor_pass l b v).1 (unitor_pass l b w).1 (by rw [unitor_nat])


end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
