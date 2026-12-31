module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program

/-- Term with authorization. -/
structure Word (e : Edict M D ι) extends Term I D where
  ok : e.TermOK toTerm

namespace Word

variable (x y : Word e)

/-- Empty word. -/
@[instance_reducible]
def pure (e : Edict M D ι) (d : D) : Word e where
  text _ := ∅
  tag := .pure d
  ok := {
    approaches := .const e.st.F.supports_zero
    width := .of_forall fun _ => Tokens.width_empty
    usage := .empty }

omit [AddCommGroup D] in
lemma own : Own e x.text := x.ok.usage

@[instance_reducible]
def cat (d : Away e.st x.text y.text) : Word e where
  text := together x.text y.text
  tag := x.tag + y.tag
  ok := {
    approaches := x.ok.approaches.add y.ok.approaches
    width := by
      filter_upwards [x.ok.width,y.ok.width,d] with i h k s
      exact (Tokens.width_union s).trans (congrArg₂ _ h k)
    usage := x.ok.usage.union y.ok.usage }

lemma letter (X : ∀ i, M.N i) (h : ∃ c, ∀ᶠ i in e.st.U.f, (M.bench i).rank (X i) ≤ c) :
    e.program.ok ⟨Batch.word x.text X, x.tag⟩ := by
  have u : Own e (Batch.word x.text X).use := by rw [Batch.use_word]; exact x.own
  refine e.ok_iff.mpr ⟨⟨x.ok.approaches,u.toAllowed,?_⟩,u,?_⟩
  · filter_upwards [x.ok.width] with i h k
    dsimp only
    rw [Batch.word_term]
    exact ⟨rfl,h⟩
  · simpa only [weight_word]

@[instance_reducible]
def pkt : e.Packet :=
  ⟨x.toTerm.sheet M, x.letter (fun _ => tUnit _) ⟨1,.of_forall fun i => by simp⟩⟩

lemma addr_eq : addr x.pkt = x.text := Batch.use_word ..

lemma aboard : Aboard x.pkt := .of_forall fun _ => ⟨()⟩

lemma compatible {p} (d : Away e.st x.text (addr p)) : Compatible x.pkt p := by
  rwa [compat, addr_eq]

lemma with_word (d : Away e.st x.text y.text) : Compatible x.pkt y.pkt :=
  x.compatible (y.addr_eq.symm ▸ d)

lemma weight_eq (i) : weight M x.pkt.val.box i = 1 :=
  (weight_word ..).trans (by simp)

lemma rank_eq : rank M e.st.U x.pkt.val.box = 1 :=
  (parcel x.pkt).tends.limUnder_eq.symm.trans (by
    rw [funext x.weight_eq]
    exact tendsto_const_nhds.limUnder_eq)

end Word

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
