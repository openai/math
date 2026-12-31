module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Independent
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport

/-!
# Hardy asynchronous paths for the low extension
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}
variable {s : Station I} {φ : Flight M n} {m : I → Marker} {a : Batch M.N}
variable {x w : Qty} {y : I → Qty} {c : ℝ}
variable [Serre.Available.{0}]
variable {v : Viewer M} {Z : Type} {r : Recipe s.U v.lamp Z} {d : Note φ}
variable {vol : Qty → ℝ} {lo hi : Qty → Prop} {allow : Permit M}
variable {b c₀ : Batch M.N} {S T : Finset ℕ}

abbrev HighPath (s : Station I) (v : Viewer M) (S T : Finset ℕ) (x : Qty) :=
  Tide.Route (meal s.U v.lamp)
    (fun _ _ g => ∃ f, mealMap s.U v.lamp f = g)
    (Tandem s v.lamp S T x)

abbrev LowPath (s : Station I) (v : Viewer M) (S T : Finset ℕ) (x : Qty) :=
  Tide.Route (meal s.U v.lamp)
    (fun _ _ g => ∃ f, Tide.Hardy s v.lamp f ∧ mealMap s.U v.lamp f = g)
    (Tandem s v.lamp S T x)

variable {i : IsoA (meal s.U v.lamp a) (meal s.U v.lamp b)}

private structure Trace (s : Station I) (v : Viewer M) (S T : Finset ℕ)
    {a b : Batch M.N} (i : IsoA (meal s.U v.lamp a) (meal s.U v.lamp b))
    (x' : Qty) (d : Note φ) (e : Exit n) : Prop where
  room : Seated s.U v.lamp (a.mul (φ.load e.1)) ↔ Seated s.U v.lamp (b.mul (φ.load e.1))
  lift : Seated s.U v.lamp (a.mul (φ.load e.1)) →
    ∃ j, HighPath s v S T x' (a.mul (φ.load e.1)) (b.mul (φ.load e.1)) j ∧
      i.hom ≫ₐ mealMap s.U v.lamp (tap v d b e) =
        mealMap s.U v.lamp (tap v d a e) ≫ₐ j.hom

variable {e : Exit n}

private lemma Trace.symm (h : Trace s v S T i x d e) : Trace s v S T i.symm x d e where
  room := h.room.symm
  lift b := by
    obtain ⟨j, r, t⟩ := h.lift (h.room.mpr b)
    refine ⟨_, r.symm, ?_⟩
    simpa using (congrArg (fun f => i.inv ≫ₐ f ≫ₐ j.inv) t.symm)

private lemma Trace.trans (h : Trace s v S T i x d e)
    {j : IsoA (meal s.U v.lamp b) (meal s.U v.lamp c₀)}
    (k : Trace s v S T j x d e) : Trace s v S T (i.trans j) x d e where
  room := h.room.trans k.room
  lift a := by
    obtain ⟨i, r, t⟩ := h.lift a
    obtain ⟨j, r', t'⟩ := k.lift (h.room.mp a)
    refine ⟨_, r.trans r', ?_⟩
    rw [IsoA.trans_hom, IsoA.trans_hom, Mor.seq_assoc, t', ← Mor.seq_assoc, t, Mor.seq_assoc]

/-- Neutrality propagates room and gives an isomorphism on meals. -/
structure Gentle (s : Station I) (v : Viewer M) : Prop where
  room {a b : _} {f : Tape M a b} : f.Neutral s v.lamp →
    (Seated s.U v.lamp a ↔ Seated s.U v.lamp b)
  iso {a b : _} {f : Tape M a b} : f.Neutral s v.lamp →
    Seated s.U v.lamp a → Seated s.U v.lamp b → (mealMap s.U v.lamp f).IsIso

private lemma trace_all (g : Gentle s v) (path : LowPath s v S T x a b i) :
    ∃ A r, RoleSpare s.U A ∧ ThinZone s.U r ∧
      ∀ {w n} {φ : Flight M n}, φ.Valid s w → Soon s φ → IsSteps s.U φ → apartFrom s A φ.all →
      ∀ {d : Note φ}, d.Uses s.U (fun j => (r j)ᶜ) → ∀ e,
        Trace s v S T i (x+w) d e := by
  induction path with
  | @edge a b i ha hb low =>
    obtain ⟨f, y, eq⟩ := low
    obtain ⟨A, hA, y⟩ := hardy_step y
    obtain ⟨r, t, u⟩ := tiny s.U v f
    refine ⟨_, _, ha.spare.union (hb.spare.union hA), t, ?_⟩
    intro w n φ h early st ds d uses e
    obtain ⟨da, ds⟩ := split_fresh ds
    obtain ⟨db, ds⟩ := split_fresh ds
    have neut := y h early st ds e.1
    refine ⟨g.room neut, fun seat => ?_⟩
    have seat' := (g.room neut).mp seat
    obtain ⟨k, l, r⟩ := g.iso neut seat seat'
    have l' := tandem_step h early da ha e.1 seat
    have r' := tandem_step h early db hb e.1 seat'
    rw [e.one, one_smul] at l' r'
    refine ⟨⟨_, k, l, r⟩, .edge l' r' ⟨_, rfl⟩, ?_⟩
    rw [← eq]
    exact tap_square h u uses (.of_forall fun _ => disjoint_compl_right) e seat hb.holds
  | symm _ ih =>
    obtain ⟨_, _, ha, t, lift⟩ := ih
    exact ⟨_, _, ha, t, fun {_ _ _} h e st d {_} u i => (lift h e st d u i).symm⟩
  | trans _ _ ih jh =>
    obtain ⟨_, _, ha, t, lift⟩ := ih
    obtain ⟨_, _, ha', t', lift'⟩ := jh
    refine ⟨_, _, ha.union ha', thin_sup t t', ?_⟩
    intro w n φ h e st d _ u i
    exact (lift h e st (split_fresh d).1
      (u.mono (.of_forall fun _ => compl_le_compl le_sup_left)) i).trans
      (lift' h e st (split_fresh d).2
        (u.mono (.of_forall fun _ => compl_le_compl le_sup_right)) i)

omit [Serre.Available] in
private lemma zero_via {C : Ac} {X Y : C} (i : IsoA X Y) (h : aid X = 0) :
    aid Y = 0 := by
  simpa using congrArg (fun f => i.inv ≫ₐ f ≫ₐ i.hom) h

lemma Plant.shift (p : Plant s v hi allow r vol) (g : Gentle s v)
    (async : ∀ {x a y m c b y' m' c' j}, hi x →
      Swell M s x a y m c → Swell M s x b y' m' c' →
      HighPath s v S T x a b j →
      ∀ z, j.hom.push (r.k x a z) = r.k x b z)
    (ha : Swell M s x a y m c) {y' m' c'} (hb : Swell M s x b y' m' c')
    (path : LowPath s v S T x a b i) (z) :
    i.hom.push (p.stretch.k x a z) = p.stretch.k x b z := by
  by_cases nz : aid (meal s.U v.lamp b) = 0
  · exact (bot_of_zero nz _).trans (bot_of_zero nz _).symm
  obtain ⟨_, _, sp, t, trace⟩ := trace_all g path
  obtain ⟨w, n, φ, d, early, st, ds, u, bst⟩ :=
    p.issues.lucky _ (sp.union ((spare ha).union (spare hb))) t
  obtain ⟨dis, ds⟩ := split_fresh ds
  obtain ⟨da, db⟩ := split_fresh ds
  have fa := early.fits p.issues.inhabited ha (nonzero p.worth ha (fun q => nz (zero_via i q))) da
  have fb := early.fits p.issues.inhabited hb (nonzero p.worth hb nz) db
  specialize bst x ha.white
  rw [p.stretch_eq ha bst fa, p.stretch_eq hb bst fb]
  have left := swell_exit bst.valid ha fa
  have right := swell_exit bst.valid hb fb
  choose j paths squares using
    fun e => (trace bst.valid early st dis u e).lift (p.worth.fits (left e))
  exact push_screen j squares (fun e => async bst.up (left e) (right e) (paths e) z)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
