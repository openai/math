module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Session
import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.PenLength

/-!
# Controller shears in a residue chamber
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Tray Table

section

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {j : ι} {b : Rig U R ι}

namespace Rig.Line

lemma fix_pick (v : b.Line j) {s} (hj : j ∉ s) (hz : ∀ i, v.coef i ∈ zone sᶜ)
    {p : b.Pick} (hp : p.Sub (b.axes s)) (t) :
    (p.move v.shear).tag t = p.tag t := by
  funext i a
  unfold Pick.tag Pick.move
  congr 1
  let e := (b i).substGate (v.shear i)
  obtain ⟨q,hq⟩ := hp i a
  change (p.port i a).trans e.port = _
  rw [hq, Port.trans_assoc]
  congr 1
  apply Port.ext
  intro x y
  rw [Port.put_trans, Port.put_port]
  apply e.toEquiv.eq_symm_apply.mp
  refine Prod.ext rfl ?_
  let z := x.2
  let u := Port.slots (fun _ => (b i).g.Solo) s
  change u.put (v.shear i z) y = v.shear i (u.put z y)
  funext k
  unfold u
  by_cases w : k = j
  · erw [w, Port.put_slots_out _ hj, v.self, v.self]
    exact dot_eq (hz i) (fun _ hd => (Port.put_slots_out (fun _ => (b i).g.Solo) hd z y).symm)
  rw [v.other _ _ w]
  by_cases h : k ∈ s
  · erw [Port.put_slots_in _ h, Port.put_slots_in _ h]
  erw [Port.put_slots_out _ h, Port.put_slots_out _ h, v.other _ _ w]

end Rig.Line
end

variable {I : Type} {U : UFrame I} {k : ℕ} {R : Type} [CommRing R] [Nontrivial R]
  {b : Rig U R (Pen k)}

namespace Rig

variable (b)

def keyLine (v : WX R k) : b.Line .u :=
  ⟨fun i d => (b i).g.lift ((nib .u + wav v : Ink R k) d), by simp⟩

lemma keyLine_zone {s} (hu : .u ∉ s) (v : WX R k) (hv : wav v ∈ block sᶜ) (i) :
    (b.keyLine v).coef i ∈ zone sᶜ := by
  intro d hd
  have hne : d ≠ .u := ne_of_mem_of_not_mem (by simpa using hd) hu
  simp [keyLine, hne, hv d hd]

lemma pen_key (v : WX R k) (a u h) :
    ∃ w : b.Line .z, w.Lifts (mark (a+u • v) u h) ∧
      (∀ i, (b.pen a u h).coef i + (b.pen a u h).coef i .u •
        ((b.keyLine v).coef i - Pi.single .u 1) = w.coef i) := by
  refine ⟨⟨_,?_⟩, ?_, fun i => rfl⟩
  · simp [pen, keyLine]
  · intro i p
    cases p <;> simp [pen, keyLine, smul_eq_mul]

end Rig

namespace Voice.Session

variable [Finite R]
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}
variable {z : b.Sensor} {q : b.Kick} {r : ℝ} (s : V.Session r z q)

lemma shears (v) : s.chamber.Shears v (V.act (b.keyLine v).shear) := by
  let f := V.act (b.keyLine v).shear
  have fix {A t} (ha : A ≤ block t) (hu : .u ∉ t) (hv : wav v ∈ block tᶜ) (x) :
      f.mapScore (V.read (b.panel A) x) = V.read (b.panel A) x := by
    rw [(s.tuned.panel A).act]
    unfold read
    rw [(b.keyLine v).fix_pick hu (b.keyLine_zone hu v hv) (b.panel_sub ha)]
  constructor
  · intro a u h t
    obtain ⟨w,l,e⟩ := b.pen_key v a u h
    have eq := (s.tuned.shear_line s.row _ _ w e).trans
      (s.tuned.lift s.row _ _ l (b.pen_lifts _ _ _))
    exact congrArg (fun x : Score L => x.ge t) eq
  · exact fun _ ha hu hv t => congrArg (fun x : Score L => x.ge t) (fix ha hu hv 1)
  · exact fun _ ha hu hv t => congrArg (fun x : Score L => x.ge t) (fix ha hu hv (-1))

end Voice.Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
