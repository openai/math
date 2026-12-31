module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matched
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SweepCanopy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Site

/-!
# The plain canopy

With pole-free reference frames, any path with harbor bound r has an
accent with the very same bound; the voltage increments are the
path voltages.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Wall _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {X : Sheet p} {D : Type}
  {q : l.Quake} {s : Bool}

namespace Canopy

private lemma exists_render {n : ℕ} {E : Type} {a : Step n E} {t : StringTag p} {x y}
    (h : a.Modifies t.z x y) : ∃ f, a.Renders t f x y ∧ f.Clean 0 := by
  obtain ⟨e,rfl,rfl⟩ := h
  exact ⟨_, a.renders_of t e, Gauge.clean_mf_of _⟩

lemma exists_plain (x : D → q.String s) : ∃ c : Canopy x, c.Good 0 0 := by
  choose f hf using fun (i : (q.profile s).Panel) (d : D) => exists_render ((x d).modifies i)
  exact ⟨⟨f, [], fun d => (x d).lat (Fin.last _)⟩,
    fun i => ⟨fun d => (x d).modifies i, fun d => (hf i d).2, fun d => (hf i d).1⟩,
    by simp, rfl, le_rfl⟩

noncomputable def plain (x : D → q.String s) := (exists_plain x).choose

lemma good_plain (x : D → q.String s) : (plain x).Good 0 0 :=
  (exists_plain x).choose_spec

lemma Good.volt_zero {x : D → q.String s} {c : Canopy x} {N} (h : c.Good 0 N) :
    c.volt = 0 := by
  funext d i
  exact Step.voltage_zero _ _ ((h.face _).clean d).pole

end Canopy

lemma walk_ofFn {n : ℕ} {E : Type} {len : ℕ}
    (a : Fin len → Stroke p n E D) (x : Fin (len+1) → D → Lat p n E)
    (src : ∀ i, x i.castSucc = (a i).src)
    (dst : ∀ i, x i.succ = (a i).dst) :
    Walk (x 0) (List.ofFn a) (x (Fin.last _)) := by
  induction len with
  | zero => simp [Walk]
  | succ len ih =>
    rw [List.ofFn_succ,Walk]
    refine ⟨src 0,?_⟩
    rw [← dst]
    exact ih _ (fun i => x i.succ) (fun i => src i.succ) (fun i => dst i.succ)

variable {I : Type} [Fintype I] [DecidableEq I] {Q : Shape (l.roster I)}
  {C : Scene Q l.field} [MatchAPI]

private lemma port_path (y : C.Path X.A) {r N} (hy : y.Harbor r N) (i : I) :
    Port X r N (fun z => (y.strings z i).lat (Fin.last _)) := by
  obtain ⟨d,hd,hp,hn⟩ := hy.dock i
  let dy := fun z : X.Pt => d.map (l.field.eval z)
  choose x hx he using fun z : X.Pt => (dy z).onshore
  let a : Fin d.len → Stroke p S.n S.Emb X.Pt := fun j =>
    ⟨d.step j, d.tag j, fun z => x z j.castSucc, fun z => x z j.succ,
      fun z => (dy z).tail j.castSucc⟩
  refine ⟨List.ofFn a, by simpa using hn, ?_, ?_⟩
  · simp only [List.mem_ofFn]
    rintro _ ⟨j,rfl⟩
    refine ⟨⟨fun z => (he z j).1, fun z => ?_, fun z => (he z j).2⟩, d.tail j.castSucc, fun _ => rfl⟩
    exact ⟨(dy z).balanced _, hp.map (l.field.eval z) _⟩
  · choose g hg using fun z : X.Pt => (Gauge.mf_pole_zero_iff _).mp (dy z).last
    refine ⟨g, ⟨d.tail (Fin.last _), fun z => (hg z).symm⟩, ?_⟩
    convert walk_ofFn a (Function.swap x) (fun _ => rfl) (fun _ => rfl) using 1
    · funext z
      exact Coset.toMer_injective (((y.end_mer z i).trans (hd.map (l.field.eval z)).symm).trans
        (hx z 0))
    · funext z
      apply Coset.toMer_injective
      rw [Coset.toMer_mk,hg]
      exact hx z _

namespace Canopy

variable {t : ℕ → S.QuakeShape} {w : Viewlet l t I} {v : Venue l t}

lemma Good.accent_path (h : w.Sees v C) {i : I}
    {x : D → (v.quake (w.slot i)).String (w.side i)} {c : Canopy x} (hc : c.Good 0 0)
    (f : X.Pt → D) (y : C.Path X.A) {r N} (hy : y.Harbor r N)
    (through : ∀ z, h.atSlot i (y.strings z) = x (f z)) :
    c.Accent X r r N f (fun z j => y.voltage (h.named i j) z) := by
  cases h
  change ∀ z, y.strings z i = _ at through
  have emp := List.length_eq_zero_iff.mp (Nat.le_zero.mp hc.bound)
  refine ⟨?_, by simp [emp], ?_⟩
  · intro j
    refine ⟨fun z => (y.evalTune z).tail ⟨i,j⟩,
      ⟨y.tune.tail ⟨i,j⟩, fun z => (y.tune.tail_map (l.field.eval z) ⟨i,j⟩).symm⟩, fun z => ?_⟩
    have hr := y.renders z ⟨i,j⟩
    dsimp only at hr
    rw [through] at hr
    have cl := (hy.map (l.field.eval z)).clean ⟨i,j⟩
    have hp := ((hc.face j).clean (f z)).pole
    refine ⟨cl,hr, ?_, ?_⟩
    · simpa only [zero_add] using ((hc.face j).renders (f z)).twin hr hp cl.pole
    · rw [Stroke.voltage,Step.voltage_zero _ _ hp,zero_add]
      simp [Viewlet.Sees.named]
      rfl
  · have wk := hc.walk
    rw [emp,Walk] at wk
    rw [← wk]
    convert port_path y hy i using 1
    funext z
    rw [through]
    rfl

end Canopy
end OAI.NumberTheory.Langlands.LatticeModifications.Gale
