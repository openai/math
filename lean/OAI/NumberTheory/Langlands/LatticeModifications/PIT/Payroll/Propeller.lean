module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll.Sponsor
public import OAI.NumberTheory.Langlands.LatticeModifications.Lapel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
variable {o : Office M D} {h : Heading D ι}
variable [AddCommGroup D] {n : ℕ} {J : I → Type} {i : I}


abbrev Entries (a : Vtx n → Atom (M.N i) Grade) :=
  ∀ u v, Edge u v → Ent (M.R i) (M.bench i).A (a u) (a v)

variable {Y : Fin n → I → Tokens} {E : Battery M}

abbrev walks (q : Hop M i n) (j : M.Mask i) : Entries q.atV :=
  fun _ _ e => q.walk j e.le

/-- Fuel for a Year's motion, before context. -/
def Spark (f : ∀ k, Op (Y k) E) (i) {a} (g : Entries (M := M) (i := i) (n := n) a) :=
  (M.bench i).rank (E i) = 1 ∧
    ∃ p : ∀ u, Posture (a u) (a u).g (E i),
      ∀ u v (e : Edge u v),
        let k := e.step.choose
        (p u).Writes (p v) (h := deg (Y k i)) ((f k).val i) (g u v e)

def Spin (f : ∀ k, Op (Y k) E) (i) {a} (g : Entries (M := M) (i := i) (n := n) a) :=
  (M.bench i).rank (E i) = 1 ∧
    ∃ (X : M.N i) (p : ∀ u, Posture (a u) (a u).g (E i ⊗ₒ X)),
      ∀ u v (e : Edge u v),
        let k := e.step.choose
        (p u).Writes (p v) (h := deg (Y k i)) (Payload.wr (M.bench i).A ((f k).val i) X) (g u v e)


theorem sparks {q : Motion M n} {v : Viewer M} {f : ∀ k, Op (Y k) (ped q)}
    (sound : ∀ᶠ i in s.U.f, (q i).Sound) (w : Executes s q v f) :
    ∀ᶠ i in s.U.f, Spark f i (walks (q i) (v.mask i)) := by
  filter_upwards [sound,w] with i a b
  refine ⟨a.rank, fun _ => .refl _, ?_⟩
  intro u t e
  obtain ⟨d,h⟩ := b u t e
  exact Posture.writes_refl d h

variable {f : ∀ k, Op (Y k) E}

section
variable {a : Vtx n → Atom (M.N i) Grade} {g : Entries a}

abbrev jump (g : Entries a) (x : Atom (M.N i) Grade) :
    Entries (fun u => x.mul (a u)) := fun _ _ e => (g _ _ e).wl x

lemma Spark.jump (u : Spark f i g) (x) : Spin f i (jump g x) := by
  obtain ⟨r,p,y⟩ := u
  exact ⟨r,x.aux, fun v => (p v).pin x rfl, fun _ _ e => (y _ _ e).pin x rfl rfl⟩

lemma Spin.jump (u : Spin f i g) (x) : Spin f i (jump g x) := by
  obtain ⟨r,X,p,y⟩ := u
  exact ⟨r, X ⊗ₒ x.aux, fun v => (p v).repin x rfl, fun _ _ e => (y _ _ e).repin x rfl rfl⟩

end


variable {a : Vtx n → Batch M.N} {g : Tapes a} {j : ∀ v, (a v i).idx}

abbrev column (g : Tapes a) (j : ∀ v, (a v i).idx) :
    Entries (fun v => (a v i).term (j v)) :=
  fun u v e => ((g u v e).val i).at (j u) (j v)

lemma Spin.audible (s : Spin f i (column g j)) {u v} (e : Edge u v) :
    Audible (g u v e) (f e.step.choose) i (j u) (j v) := by
  obtain ⟨r,X,p,y⟩ := s
  refine ⟨r,fun A B ha hb => ⟨X,?_⟩⟩
  unfold PlaysEdge
  rw [ha,hb]
  exact ⟨p _,p _,y _ _ e⟩

lemma Spin.choir (s : Spin f i (column g j)) : Choir g f i j := by
  obtain ⟨r,X,p,y⟩ := s
  refine ⟨r,fun A ha => ⟨X,?_⟩⟩
  unfold PlaysBox
  let P (z : Vtx n → Grade) :=
    ∃ t : ∀ v, Posture ((a v i).term (j v)) (z v) (E i ⊗ₒ X),
      ∀ u v (e : Edge u v),
        let k := e.step.choose
        (t u).Writes (t v) (h := deg (Y k i)) (Payload.wr (M.bench i).A ((f k).val i) X)
          (column g j u v e)
  show P (fun v => deg (A v))
  rw [funext ha]
  exact ⟨p,y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
