module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Cut
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Rect

/-!
# From replays to splits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac Classical
open Shadow

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

namespace Wires.Frame

variable {F : W.Frame d} {X : d.R}

namespace CutData

variable (c : F.CutData X)

/-- The two idempotents have triangular action for every operator commuting with X. -/
theorem preserves (hF : F.Sound) {x : d.R} (hx : Commute X x) :
    let e := F.put c.B.u c.B.ker.e
    let r := F.put c.B.u c.B.quot.e
    let y := d.move c.p x
    y * e = e * y * e ∧ r * y = r * y * r := by
  intro e r y
  have total : e + r = 1 := by
    unfold e r
    rw [← hF.add, c.B.total, hF.aid]
  obtain ⟨h,hh⟩ := c.ker.split
  have re : r = F.put c.B.u h * d.move c.p X := by
    rw [c.read, ← hF.seq, hh]
  have zero : d.move c.p X * e = 0 := by
    unfold e
    rw [c.read, ← hF.seq, show c.B.ker.e ≫ₐ c.f = 0 from c.ker.zero]
    exact (add_left_cancel (a := F.put c.B.u 0)
      (by rw [← hF.add, add_zero, add_zero]))
  have m := (hx.map (d.move c.p)).eq
  change _ * y = y * _ at m
  have z : r * y * e = 0 := by
    rw [re, mul_assoc (F.put _ h), m, mul_assoc, mul_assoc, zero, mul_zero, mul_zero]
  exact ⟨by rw [← add_zero (e*y*e), ← z, ← add_mul, ← add_mul, total, one_mul],
    by rw [← zero_add (r*y*r), ← z, ← mul_add, total, mul_one]⟩

theorem disjoint (s : Finset P.I) (hs : Disjoint (s : Set P.I) c.J) :
    Disjoint (s.map c.p.emb) c.B.u.rows := by
  rw [Finset.disjoint_left]
  intro i hi hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  have h := Set.disjoint_left.mp hs hj
  rw [Place.emb_apply, c.fixes j h] at hu
  exact h (c.inside hu)

variable {R : Type} {ρ σ τ : R → d.R} {b : R}

theorem splits [W.Laws] (c : F.CutData (ρ b)) (hF : F.Sound)
    (hk : Replays Subtype.val d F.put c.p c.B.u c.B.v c.B.ker ρ σ)
    (hq : Replays Subtype.val d F.put c.p c.B.u c.B.w c.B.quot ρ τ) :
    F.Splits ρ b σ τ where
  sparse := by
    refine ⟨c.J, c.count, fun s hs x hx => ?_⟩
    have fixed : d.move c.p (ρ x) = ρ x :=
      (d.move_congr (q := 1) hx (fun i hi =>
        c.fixes _ (Set.disjoint_left.mp hs hi))).trans (d.move_one _)
    exact ⟨(hk.disjoint hx (c.disjoint s hs)).trans fixed,
      (hq.disjoint hx (c.disjoint s hs)).trans fixed⟩
  joint s := by
    obtain ⟨s',hx⟩ := d.cover (ρ b)
    obtain ⟨π, hπ⟩ := c.p.approximate (s ∪ s')
    let q := (π⁻¹).val
    have inv (i) (hi : i ∈ s ∪ s') : q (c.p i) = i := by
      rw [← hπ i hi]
      change ((π⁻¹).val * π.val) i = _
      simp
    have undo {x} (hx : x ∈ d.onWord (s ∪ s')) : d.move q (d.move c.p x) = x := by
      rw [← d.move_mul]
      exact (d.move_congr (q := 1) hx inv).trans (d.move_one _)
    obtain ⟨t,hu,ht,hsub⟩ := spectator c.B.u (s.map c.p.emb)
    have free (z : Finset P.I) (hz : ∀ i, c.p i ∉ z) : Disjoint z t.rows := by
      rw [ht]
      refine Disjoint.mono_right Finset.sdiff_subset ?_
      rw [Finset.disjoint_right]
      intro i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact hz j
    have hv := free _ hk.fresh
    have hw := free _ hq.fresh
    let U := c.B.u.pair t hu
    let B' : Block P := ⟨U.move q, c.B.v.pair t hv, c.B.w.pair t hw,
      c.B.ker.pad _, c.B.quot.pad _, (c.B.fork.pad _).total⟩
    refine ⟨B', c.f ▷ₐ t.obj, ?_, ?_, c.ker.pad _, ?_, fun x hx => ?_⟩
    · change s ⊆ (U.move q).rows
      rw [Pool.Word.rows_move]
      intro i hi
      exact Finset.mem_map.mpr ⟨c.p i, hsub (Finset.mem_map.mpr ⟨_, hi, rfl⟩),
        inv i (Finset.mem_union_left _ hi)⟩
    · change ρ b = F.put (U.move q) _
      rw [← hF.move, hF.put_pad, ← c.read,
        undo (d.mono Finset.subset_union_right hx)]
    · have a := (W.clear_aid t.obj).strict
      exact ⟨⟨c.valid.ker.i.tensor a, c.valid.ker.p.tensor a⟩,
        ⟨c.valid.quot.i.tensor a, c.valid.quot.p.tensor a⟩⟩
    · obtain ⟨g,hg⟩ := hF.exists_put U (d.mono hsub (d.move_mem c.p hx))
      refine ⟨g, ?_, hk.replay x t hu hv g hg.symm, hq.replay x t hu hw g hg.symm⟩
      change ρ x = F.put (U.move q) _
      rw [← hF.move, hg, undo (d.mono Finset.subset_union_left hx)]

end CutData

theorem Good.splittable [W.Laws] {s : Scores A d.R} (hF : F.Good s)
    (rect : F.Rect) (split : W.KerSplit) :
    F.Splittable s := by
  intro R _ _ ρ b hr h0 h1
  obtain ⟨t,ht⟩ := d.cover (ρ b)
  obtain ⟨c,_⟩ := hF.exists_cut split hr h0 h1 ∅ (by simpa using P.pos) ⟨t,by simp,ht⟩
    P.wire id id (fun t => (P.fiber t).ge) (fun _ => rfl) (fun _ => rfl)
  have h (x : R) := c.preserves hF.toSound ((Commute.all b x).map ρ)
  obtain ⟨σ,hk⟩ := rect.canReplay hF.toSound ρ c.p _ _ c.B.ker c.uv c.fresh_v
    (.inl fun x => (h x).1)
  obtain ⟨τ,hq⟩ := rect.canReplay hF.toSound ρ c.p _ _ c.B.quot c.uw c.fresh_w
    (.inr fun x => (h x).2)
  exact ⟨σ, τ, c.splits hF.toSound hk hq⟩
