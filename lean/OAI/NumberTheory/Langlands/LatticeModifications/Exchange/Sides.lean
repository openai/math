module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Order
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.CornerFrames

/-!
# Adjacent exchange for actual strings

`Sides` packages two orders sharing step and auxiliary data,
useful e.g. for quake pairs/core boundary points. Compatibility is
agreement at the meeting vertices. Across an open wall, every string
on either side belongs to a unique such pair. Depth transfer with a
uniform additive loss also allows perturbation of tags.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

structure Sides (n : ℕ) (E I : Type) where
  aux : PanelData
  order : Bool → List I
  step : I → Step n E
  rank_one : ∀ i, (step i).rank = 1
  nodup : ∀ s, (order s).Nodup
  mem : ∀ s i, i ∈ order s
  perm : Equiv.Perm E

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Sides

variable {n : ℕ} {E I : Type} {i j : I}

variable {p : ℕ} {K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

open Tags _root_.OAI.NumberTheory.Langlands.Witt

variable (S : Sides n E I)

abbrev arr (s : Bool) : Arrangement n E I :=
  ⟨S.order s, S.step, S.aux, S.rank_one, S.nodup s, S.mem s⟩

abbrev Panel := I ⊕ Fin S.aux.m

abbrev tags (f : S.Panel → Tag p K) (s : Bool) :=
  ofTag (S.arr s).profile S.perm fun k => f ((S.arr s).panelEquiv k)

abbrev Rope (f : S.Panel → Tag p K) (s : Bool) := (S.tags f s).String

def Through (f g : S.Panel → Tag p K) (d : ℝ) : Prop :=
  ∀ k, (f k).α - (g k).α ∈ integralDepth p K d

def Paid (f : S.Panel → Tag p K) (s t : Bool) (c : ℝ) : Prop :=
  0 ≤ c ∧
    (Plain (S.arr s) (S.arr t) ∨
      ∃ i j, Flip (S.arr s) (S.arr t) i j ∧
        ∃ r, Separates (f (.inl i)) (f (.inl j)) r ∧ -Real.log ‖r‖ ≤ c)

variable {S} {f g : S.Panel → Tag p K}
variable {s t : Bool} {c d : ℝ}

def Matches (x : S.Rope f s) (y : S.Rope f t) : Prop :=
  (∀ k, x.aux k = y.aux k) ∧
    (∀ u v, Meets (S.arr s) (S.arr t) u v → x.lat u = y.lat v)

structure Tracks (d : ℝ) (x : S.Rope f s) (x' : S.Rope g s) : Prop where
  lat (u) : Coset.Close (depth p K d) (x.lat u) (x'.lat u)
  aux (k) : Coset.Close (depth p K d) (x.aux k) (x'.aux k)

lemma Paid.symm (h : S.Paid f s t c) : S.Paid f t s c := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with p | ⟨i, j, e, r, hr, le⟩
  · exact .inl p.symm
  · exact .inr ⟨j, i, e.symm, r, hr.symm, le⟩

lemma Paid.sides (h : S.Paid f false true c) (s t) : S.Paid f s t c := by
  cases s <;> cases t
  · exact ⟨h.1, .inl rfl⟩
  · exact h
  · exact h.symm
  · exact ⟨h.1, .inl rfl⟩

lemma Paid.perturb (h : S.Paid f s t c) (hlt : c < d) (e : S.Through f g d) :
    S.Paid g s t c := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with p | ⟨i, j, p, r, hr, le⟩
  · exact .inl p
  · exact .inr ⟨i, j, p, r, hr.perturb (le.trans_lt hlt) (e _) (e _), le⟩

lemma Matches.refl (x : S.Rope f s) : Matches x x :=
  ⟨fun _ => rfl, fun _ _ e => congrArg _ (Fin.ext e.val)⟩

lemma Matches.symm {x : S.Rope f s} {y : S.Rope f t} (h : Matches x y) : Matches y x :=
  ⟨fun k => (h.1 k).symm, fun _ _ e => (h.2 _ _ e.symm).symm⟩

local notation "A" => WittVector p (unitBall K)
local notation "R" => Frame p K

lemma travel_iff (i : I) (X Y : Coset n E A R) :
    ((S.arr s).profile.step (.inl (pos (S.arr s) i))).Modifies
      ((S.tags f s).z (.inl (pos (S.arr s) i))) X Y ↔
    (S.step i).Modifies (f (.inl i)).z X Y := by
  change ((S.arr s).profile.word.get (pos (S.arr s) i)).Modifies
    (f (.inl ((S.arr s).legEquiv (pos (S.arr s) i)))).z X Y ↔ _
  rw [Arrangement.word_get, pos, Equiv.apply_symm_apply]

lemma travel (x : S.Rope f s) (i : I) :
    (S.step i).Modifies (f (.inl i)).z (x.lat (src (S.arr s) i)) (x.lat (dst (S.arr s) i)) :=
  (travel_iff (s := s) ..).mp (x.leg (pos (S.arr s) i))

lemma deliver (x : S.Rope f s) (L : (S.arr t).profile.Vertex → Coset n E A R)
    (hL : ∀ u v, Meets (S.arr s) (S.arr t) u v → x.lat u = L v)
    (hleg : ∀ k, (S.step k).Modifies (f (.inl k)).z (L (src (S.arr t) k)) (L (dst (S.arr t) k))) :
    ∃ y : S.Rope f t, Matches x y := by
  refine ⟨⟨L, x.aux, ?_, ?_, x.auxMod⟩, fun _ => rfl, hL⟩
  · rw [← hL _ _ meets_zero, ← hL _ _ meets_last]
    exact x.start
  · intro m
    obtain ⟨k, rfl⟩ := (S.arr t).legEquiv.symm.surjective m
    exact (travel_iff ..).mpr (hleg k)

lemma Paid.exists_match (kit : ActualKit) [CompleteSpace K] (h : S.Paid f s t c)
    (x : S.Rope f s) : ∃ y : S.Rope f t, Matches x y := by
  rcases h.2 with e | ⟨i, j, e, r, hr, -⟩
  · let L := x.lat ∘ (peer (S.arr t) (S.arr s))
    have hL : ∀ u v, Meets (S.arr s) (S.arr t) u v → x.lat u = L v :=
      fun _ _ w => congrArg x.lat (Fin.ext w.val)
    apply deliver x L hL
    intro k
    rw [← hL _ _ (e.inbound k), ← hL _ _ (e.outbound k)]
    exact travel x k
  have fwd := travel x i
  rw [e.middle] at fwd
  obtain ⟨Z, ⟨hZ, hZ'⟩, -⟩ :=
    kit.exchange hr (S.rank_one i) (S.rank_one j) fwd (travel x j)
  let L := Function.update (x.lat ∘ peer (S.arr t) (S.arr s)) (dst (S.arr t) j) Z
  have hL : ∀ u v, Meets (S.arr s) (S.arr t) u v → x.lat u = L v := by
    intro u v w
    unfold L
    rw [Function.update_of_ne (e.symm.meets.mp w.symm).2]
    exact congrArg x.lat (Fin.ext w.val)
  have hmid : L (dst (S.arr t) j) = Z := Function.update_self ..
  apply deliver x L hL
  intro k
  by_cases hi : k = i
  · rw [hi, ← e.symm.middle, hmid, ← hL _ _ e.last]
    exact hZ'
  by_cases hj : k = j
  · rw [hj, hmid, ← hL _ _ e.first]
    exact hZ
  rw [← hL _ _ (e.inbound hi hj), ← hL _ _ (e.outbound hi hj)]
  exact travel x k

lemma Matches.into {x : S.Rope f s} {y : S.Rope f t} (h : Matches x y)
    (e : Flip (S.arr s) (S.arr t) i j) :
    (S.step j).Modifies (f (.inl j)).z
      (x.lat (src (S.arr s) i)) (y.lat (dst (S.arr t) j)) := by
  rw [h.2 _ _ e.first]
  exact travel y j

lemma Matches.out {x : S.Rope f s} {y : S.Rope f t} (h : Matches x y)
    (e : Flip (S.arr s) (S.arr t) i j) :
    (S.step i).Modifies (f (.inl i)).z
      (y.lat (dst (S.arr t) j)) (x.lat (dst (S.arr s) j)) := by
  rw [h.2 _ _ e.last, e.symm.middle]
  exact travel y i

lemma Paid.vertex (h : S.Paid f s t c) (v) :
    (∃ u, Meets (S.arr s) (S.arr t) u v) ∨
    ∃ i j, Flip (S.arr s) (S.arr t) i j ∧ v = dst (S.arr t) j ∧
      ∃ r, Separates (f (.inl i)) (f (.inl j)) r ∧ -Real.log ‖r‖ ≤ c := by
  rcases h.2 with e | ⟨i, j, e, he⟩
  · exact .inl ⟨peer (S.arr t) (S.arr s) v, e.meets.mpr rfl⟩
  by_cases hv : v = dst (S.arr t) j
  · exact .inr ⟨i, j, e, hv, he⟩
  · exact .inl ⟨peer (S.arr t) (S.arr s) v, (e.symm.meets.mpr ⟨rfl, hv⟩).symm⟩

lemma Paid.unique_match (kit : ActualKit) (h : S.Paid f s t c)
    {x : S.Rope f s} {y z : S.Rope f t} (hy : Matches x y) (hz : Matches x z) : y = z := by
  apply Tags.String.ext
  · funext v
    rcases h.vertex v with ⟨u, e⟩ | ⟨i, j, e, rfl, r, hr, -⟩
    · rw [← hy.2 _ _ e, ← hz.2 _ _ e]
    · exact kit.corner_eq hr (hy.out e) (reverse (hy.into e)) (hz.out e) (reverse (hz.into e))
  · funext k; rw [← hy.1 k, ← hz.1 k]

theorem Paid.exchange (kit : ActualKit) [CompleteSpace K] (h : S.Paid f s t c)
    (x : S.Rope f s) : ∃! y : S.Rope f t, Matches x y :=
  existsUnique_of_exists_of_unique (h.exists_match kit x) (fun _ _ => h.unique_match kit)

lemma close_flat (hd : d ≤ 0) (X Y : Coset n E A R) :
    Coset.Close (depth p K d) X Y := by
  have h0 : (1 : R) ∈ depth p K 0 := by
    simpa using map_depth_iff.mpr (mem_loss (p := p) (t := (1 : unitBall K)) one_ne_zero)
  rw [(Ideal.eq_top_iff_one _).mpr (depth_anti hd h0)]
  cases X
  cases Y
  apply Coset.close_mk_of_congr
  rw [Gauge.congr_iff]
  intros; exact Submodule.mem_top

/-- Uniform depth transfer across every paid exchange. Tags may also be
perturbed through the larger depth. -/
theorem Paid.transfer (kit : ActualKit) (h : S.Paid f s t c)
    (ht : S.Through f g (d + c))
    {x : S.Rope f s} {x' : S.Rope g s} {y : S.Rope f t} {y' : S.Rope g t}
    (hy : Matches x y) (hy' : Matches x' y')
    (hx : Tracks (d + c) x x') : Tracks d y y' := by
  have le : d ≤ d + c := le_add_of_nonneg_right h.1
  constructor
  · intro v
    rcases h.vertex v with ⟨u, e⟩ | ⟨i, j, e, rfl, r, hr, hc⟩
    · rw [← hy.2 _ _ e, ← hy'.2 _ _ e]
      exact (hx.lat u).mono (depth_anti le)
    rcases le_or_gt d 0 with hd | hd
    · exact close_flat hd _ _
    have hl : -Real.log ‖r‖ < d + c := hc.trans_lt (lt_add_of_pos_left _ hd)
    exact (kit.corner_perturb hr (hy.out e) (reverse (hy.into e)) (hy'.out e)
      (reverse (hy'.into e)) hl (ht _) (ht _) (hx.lat _) (hx.lat _)).mono
      (depth_anti (le_sub_iff_add_le.mpr (by gcongr)))
  · intro k
    rw [← hy.1 k, ← hy'.1 k]
    exact (hx.aux k).mono (depth_anti le)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Sides
