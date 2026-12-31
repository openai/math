module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-!
Packet arrows admitting reps with prescribed supports.
-/

open Program Filter

variable {r s : Region M} {p q t : e.Packet}

def Supported (r : Region M) (f : p ⟶ q) :=
  ∃ g, e.program.Go false p.val q.val g ∧ g.Uses e.st.U r ∧ e.program.arrow p q g = f

namespace Supported

variable {f f' : p ⟶ q}

lemma id (p : e.Packet) : Supported r (𝟙 p) :=
  ⟨_,.id _,MX.uses_id,rfl⟩

lemma comp (h : Supported r f) {g : q ⟶ t} (k : Supported r g) : Supported r (f ≫ g) := by
  obtain ⟨_,a,b,rfl⟩ := h
  obtain ⟨_,c,d,rfl⟩ := k
  exact ⟨_,.seq q.ok a c,b.seq d,(e.program.arrow_comp a c).symm⟩

lemma zero : Supported r (0 : p ⟶ q) :=
  ⟨_,e.program.go_zero ..,MX.uses_zero,map_zero _⟩

lemma add (h : Supported r f) (k : Supported r f') : Supported r (f+f') := by
  obtain ⟨_,a,b,rfl⟩ := h
  obtain ⟨_,c,d,rfl⟩ := k
  exact ⟨_,a.add c,b.add d,map_add ..⟩

lemma smul (h : Supported r f) (c : ℚ) : Supported r (c • f) := by
  obtain ⟨_,a,b,rfl⟩ := h
  exact ⟨_,a.smul c,b.smul c,map_smul ..⟩

lemma mono (h : Supported r f) (d : r ≤ s) : Supported s f :=
  let ⟨_,a,b,c⟩ := h
  ⟨_,a,b.mono (.of_forall d),c⟩

lemma exists_thin (f : p ⟶ q) : ∃ r, ThinZone e.st.U r ∧ Supported r f := by
  obtain ⟨r,t,u⟩ := MX.tiny (U := e.st.U) (e.program.rep f)
  exact ⟨_,.of_forall t,_,e.program.go_rep f,u,e.program.arrow_rep f⟩

end Supported

lemma thin_sup {U : UFrame I} (a : ThinZone U r) (b : ThinZone U s) :
    ThinZone U (r ⊔ s) :=
  (a.and b).mono fun _ h => Store.tiny_sup _ h.1 h.2

lemma supported_family {J : Type*} [Finite J] {p q : J → e.Packet} (f : ∀ j, p j ⟶ q j) :
    ∃ r, ThinZone e.st.U r ∧ ∀ j, Supported r (f j) := by
  let := Fintype.ofFinite J
  choose r t u using fun j => Supported.exists_thin (f j)
  refine ⟨Finset.univ.sup r,?_,fun j => (u j).mono (Finset.le_sup (Finset.mem_univ j))⟩
  exact Finset.sup_induction (.of_forall fun _ => Store.tiny_bot _)
    (fun _ h _ => thin_sup h) (fun j _ => t j)

lemma bank_sdiff {U : UFrame I} (a : BankZone U r) (b : ThinZone U s) :
    BankZone U (fun i => r i \ s i) :=
  (a.and b).mono fun _ h => h.1.sdiff h.2

def Outside (r : Region M) : Region M := fun i => (r i)ᶜ

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
