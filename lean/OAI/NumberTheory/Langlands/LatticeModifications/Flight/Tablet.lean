module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.DialLamp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ink
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Single-term incarnations

Realizing columns as entries on singletons, also in front of a
spectator (in the application this is the frozen grain).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Tablet

open Supply PIT Tender
open scoped Ac

variable {I : Type} {M : Machine I} {i : I}

public abbrev View (J : Type) (u : Pkt (M.N i) Grade) (W : Tokens) (S : M.N i) :=
  Dial M i u (fun _ : J => W) (fun _ => S)

variable (p : Lamp (M.bench i))

public abbrev light (u : Pkt (M.N i) Grade) :=
  p.eye.eval (M.wire i u)

public abbrev Slate (u v : Pkt (M.N i) Grade) :=
  Mat (M.R i) (M.bench i).A u v

public abbrev read {u v} (f : Slate (M := M) (i := i) u v) :
    Mor (light p u) (light p v) :=
  p.eye.map (M.fire i f)

variable {J : Type} [Fintype J] [Unique J]
variable {W Y Z : Tokens} {S T : M.N i} {u v : Pkt (M.N i) Grade}

public def panel (x : View J u W S) :
    IsoA (p.eye.eval (M.V i W ⊗ₒ S)) (light p u) :=
  let c := x.cord p
  ⟨c.incl default,c.proj default,c.diag _,by simpa only [Fintype.sum_unique] using c.total⟩


lemma square (x : View J u W S) (z : View J v Z T) (f : Slate u v) :
    (panel p x).hom ≫ₐ read p f =
      p.eye.map (x.entry z f default default) ≫ₐ (panel p z).hom := by
  have cel : (panel p x).hom ≫ₐ read p f ≫ₐ (panel p z).inv =
      p.eye.map (x.entry z f default default) := x.cord_cell z p f default default
  rw [← cel, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

public lemma imprint (rich : p.eye.Rich)
    (x : View J u W S) (z : View J v Z T)
    (h : deg W + deg Y = deg Z)
    (c : Mor (p.eye.eval S) (p.eye.eval (M.V i Y ⊗ₒ T))) :
    ∃ f : Slate u v,
      (panel p x).hom ≫ₐ read p f = p.eye.active.wl _ c ≫ₐ
        p.eye.eval.map ((tAssoc ..).inv ≫ₐ (M.book i).mul W Y Z ▷ₐ T) ≫ₐ (panel p z).hom := by
  obtain ⟨a,rfl⟩ := rich.onto c
  have wr := x.writes_write z (fun _ => a) (fun _ => h)
  refine ⟨x.write z (fun _ => a) (fun _ => h),(square p x z _).trans ?_⟩
  rw [wr.entry, Payload.act, p.eye.map_seq, p.eye.map_wl, p.eye.map_passive,Mor.seq_assoc]

lemma switch (h : deg W + deg Y = deg Z) (a : EntryCoin M i W) :
    p.eye.map (put M i Y W Z a) =
      beam p.eye ((M.book i).mul W Y Z) (p.eye.map a) := by
  have k : (M.book i).mul Y W Z = (tBraid ..).hom ≫ₐ (M.book i).mul W Y Z := by
    rw [Machine.bookMul ((add_comm ..).trans h), Machine.bookMul h]
    exact (M.R i).braid ..
  unfold put beam
  rw [p.eye.map_seq, p.eye.map_seq,p.eye.map_passive,p.eye.map_passive,p.eye.map_wl,k,p.eye.eval.map_seq]
  erw [raₐ% p.eye.active.wl_braid]
  have e : (tRUnit (M.V i Y)).inv ≫ₐ (tBraid ..).hom = (tLUnit _).inv := by strings
  rw [← Mor.seq_assoc, ← p.eye.eval.map_seq,e]

lemma dash (y : View J u Y S) (z : View J v Z S)
    {a : EntryCoin M i W} {f : Slate u v}
    (ink : y.Ink z (fun _ => a) f) :
    (panel p y).hom ≫ₐ read p f = p.eye.active.wr
      (beam p.eye ((M.book i).mul W Y Z) (p.eye.map a)) S ≫ₐ (panel p z).hom := by
  rw [square, ink.diagonal.diag,p.eye.map_wr, switch p ((add_comm ..).trans (ink.writes.gain default))]

section
variable {d : Pkt (M.N i) Grade} {A B C : Tokens}

public abbrev tandem (x : View J u W S) (y : View J d Y T)
    (h : deg W + deg Y = deg Z) :
    View (J × J) (u.mul d) Z (S ⊗ₒ T) :=
  x.mul y (fun _ _ => h)


omit [Unique J] in
public lemma inscribe [Unique (J × J)] (rich : p.eye.Rich)
    (x : View J u A S) (y : View J v B S) (z : View J d C T)
    (e : deg A + deg C = deg Y) (k : deg B + deg C = deg Z)
    (h : deg A + deg W = deg B)
    (a : Mor (p.eye.eval (tUnit _)) (p.eye.eval (M.V i W))) :
    ∃ f : Slate u v,
      (panel p (tandem x z e)).hom ≫ₐ read p (f.wr d) =
        p.eye.active.wr (beam p.eye ((M.book i).mul W Y Z) a) (S ⊗ₒ T) ≫ₐ
          (panel p (tandem y z k)).hom := by
  obtain ⟨c,rfl⟩ := rich.onto a
  have ink := x.ink_paint y (fun _ => c) (fun _ => h)
  exact ⟨_,dash p _ _ (ink.wr z (fun _ _ => e) (fun _ _ => k))⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Tablet
