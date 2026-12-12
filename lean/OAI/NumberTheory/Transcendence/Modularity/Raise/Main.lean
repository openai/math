module

public import OAI.NumberTheory.Transcendence.Modularity.Raise.Typed
public import OAI.NumberTheory.Transcendence.Modularity.Raise.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Counts
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Sign
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Eisen

/-!
Synthesis of level raising
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)

namespace Raising

open JL GLq Filter
open scoped Topology

variable {p q r : Primes} {S : Finset Primes}

open Arith Arith.Local

variable {ρ : Res p} {P : Panel} {s : ℤ} {D : Definite S} {e : Entry}

structure Ready (ρ : Res p) (P : Panel) (h : q ∉ S) (v : D.aut) : Prop where
  prim : Primitive p v
  sp : v ∈ sphere D.aut h
  ty : Typed p q P D.aut v
  t {r : Primes} (hr : r ≠ p) (b : P r = .sph) (k : r ∉ S) :
    ∃ z : ℂ, heck D.aut k v = z • v ∧ Red p z (ρ.tr (FrobQ r))
  cent_eq {r : Primes} (hr : r ≠ p) (b : P r = .sph) (k : r ∉ S) :
    ∃ z : ℂ, cent D.aut k v = z • v ∧ Red p z 1
  u {r : Primes} (hr : r ≠ p) {i} (b : P r = .st i) (k : r ∈ S) :
    ∃ z : ℂ, uniform D.aut k v = z • v ∧ Close p z i

variable {v : D.aut} {h : q ∉ S}

namespace Ready

variable (init : Ready ρ P h v)
include init

lemma approx [Hecke] (start : Start p h s v) (w : Watch S p q P) :
    Near p (op D.aut h w (old h s v)) (target ρ s w • old h s v) := by
  cases w with
  | T k hr ne b =>
    obtain ⟨z, e, r⟩ := init.t hr b k
    rw [op, ← (old_local h s k ne.symm).map_heck, e, map_smul]
    exact Near.scalar (r.close (Red.val _)) start.whole
  | S k hr ne b =>
    obtain ⟨z, e, r⟩ := init.cent_eq hr b k
    rw [op, ← (old_local h s k ne.symm).map_cent, e, map_smul]
    exact Near.scalar (r.close (Red.one _)) start.whole
  | U k hr i b =>
    obtain ⟨z, e, r⟩ := init.u hr b k
    have eq : old h s (uniform D.aut k v) = uniform D.aut k (old h s v) :=
      old_respects h s ⊤ _ ⟨trivial, split_rg k _⟩ v
    rw [op, ← eq, e, map_smul]
    exact Near.scalar r start.whole
  | W => exact start.fricke_near

lemma gap_unit (hr : r ≠ p) (b : P r = .sph) (k : r ∉ S)
    (ne : ρ.tr (FrobQ r)^2 ≠ (r.val + 1 : ZMod p)^2) :
    GapUnit p k v := by
  obtain ⟨t, e, rt⟩ := init.t hr b k
  obtain ⟨z, d, rz⟩ := init.cent_eq hr b k
  have rd := (rt.pow 2).sub ((((Red.natCast p r).add (Red.one p)).pow 2).mul rz)
  rw [mul_one] at rd
  refine GapUnit.mk ?_ rd (sub_ne_zero.mpr ne)
  rw [gap_apply, e, map_smul, e, d, smul_smul, smul_smul, ← sub_smul, pow_two t]

theorem finish [Definite.Theory] [JLSS] [ProductTheory] [Packets] [JLResult] [Theory]
    [FrobeniusDensity]
    (a : Shape p P S) (g : ρ.Good)
    (hp : q ≠ p) (b : P q = .sph) (hs : s^2 = 1)
    (ht : ρ.tr (FrobQ q) = (q.val + 1 : ZMod p) * s) :
    (P.set q (.st s)).Fires ρ := by
  have start : Start p h s v :=
    ⟨hs, init.prim, init.sp, by rw [mul_comm, ← ht]; exact init.t hp b h,
      init.cent_eq hp b h⟩
  obtain ⟨H, big⟩ := Raising.big p D
  obtain ⟨J, f, le, norm, fix⟩ :=
    (big.full h hp).refine (D.adm.smooth.stab_isOpen v) (mem_sphere.mp init.sp)
  obtain ⟨r, ⟨hr, ne, br, inc⟩, -, tr, -⟩ := g.exists_gap _
    ((eventually_cofinite_ne p).and ((eventually_cofinite_ne q).and
      (a.tame.ae.and (eventually_sg f.co.nhds))))
  have k := a.sph hr br
  have full := big.full k hr
  have st : Stage D h k J H :=
    ⟨a.odd, f, ⟨f.co, fun hg => full.proj (le hg), fun hx => inc k _ hx⟩, full,
     big.neat, le, norm⟩
  have u := init.gap_unit hr br k tr
  obtain ⟨F, m, c, cy⟩ := st.correct start (Rep.le_stab.mp fix) u
  have ty := init.ty.respects a big m
  have nx := start.old_nonzero a.odd (init.ty.sph hr ne k br) u
  exact extract a nx (init.approx start) c ty cy (ty.sph hr ne k br) (u.oldUnit ne.symm)

end Ready

theorem Piece.ready [Packets] [Theory] [Definite.Theory] [Weighted]
    (a : Shape p P S) (g : ρ.Good)
    (hp : q ≠ p) (b : P q = .sph) (h : q ∉ S)
    (piece : Piece D) (pk : Packet piece.π e)
    (res : e.Residual ρ) (tests : P.Tests p e) :
    ∃ v : D.aut, Ready ρ P h v := by
  obtain ⟨x, n, sp, t⟩ := pk.typed piece.ai.smooth a tests hp b h
  obtain ⟨_, attach⟩ := res.exists_attached g
  have aux {r} (hr : r ≠ p) (br : P r = .sph) (k : r ∉ S) :
      x ∈ sphere piece.π k ∧ e.From r ρ := by
    have m : x ∈ sphere piece.π k := by
      by_cases ne : r = q
      · subst r; exact sp
      · exact t.sph hr ne k br
    exact ⟨m, attach.from_of_good g hr (pk.good m n)⟩
  obtain ⟨c, pr⟩ := primitive p ((map_ne_zero_iff _ piece.inj).mpr n)
  let L := c • piece.inc
  refine ⟨L x, pr, (local_map h L).on_sphere sp, t.map a L, ?_, ?_, ?_⟩
  · intro r hr br k
    obtain ⟨m, u, -⟩ := aux hr br k
    refine ⟨_, ((local_map k L).map_heck _).symm.trans ?_, u⟩
    rw [pk.heck_eq m, map_smul]; rfl
  · intro r hr br k
    obtain ⟨m, -, u⟩ := aux hr br k
    refine ⟨_, ((local_map k L).map_cent _).symm.trans ?_, u⟩
    rw [pk.cent_eq m, map_smul]; rfl
  · intro r hr i br k
    have hit := tests r hr
    rw [br, Probe.st_hits_iff] at hit
    obtain ⟨χ, st, -, u⟩ := hit
    refine ⟨_, (L.isIntertwining _ _ _ _).symm.trans
      (show L (uniform piece.π k x) = _ from ?_), u⟩
    rw [pk.uniform_eq k st, map_smul]

lemma shape (t : P.Tame p) : ∃ S, Shape p P S := by
  classical
  have f : {r | ¬(r ≠ p → (P r).Basic)}.Finite :=
    (eventually_cofinite.mp (t.ae.mono (fun _ e _ => ⟨_, e⟩)))
  let S := f.toFinset
  have rule {r} (hr : r ≠ p) : r ∉ S ↔ (P r).Basic := by simp [S, hr]
  rcases Nat.even_or_odd S.card with ev | od
  · have h : p ∉ S := by simp [S]
    refine ⟨insert p S, t, ?_, fun hr => ?_⟩
    · rw [Finset.card_insert_of_notMem h]; exact ev.add_one
    · simpa [hr] using rule hr
  · exact ⟨S, t, od, rule⟩

lemma fire_super [Packets] [Theory] [Pat.Counts] (g : ρ.Good) (t : P.Tame p) (fire : P.Fires ρ) :
    ∃ f, (two f).Residual ρ ∧ P.Tests p (two f) ∧ Super ((two f).loc p) := by
  obtain ⟨m, hm, occ⟩ := fire.exists_occurs
  obtain ⟨χ, hc, pow, test⟩ := Types.force_super p m (by omega) (co_Kp p m)
  let b := Probe.basic (Test.ofChar (co_Kp p m) χ hc)
  have tidy : b.Tidy := Kp_anti p hm
  have ag : (P.set p (.prin m)).Agree p (P.set p b) := by
    intro r
    by_cases h : r = p
    · subst r
      rw [Panel.set_self, Panel.set_self]
      exact .char (fun x => (Red.one p).close (Red.of_prime (pow x)))
    · rw [Panel.set_ne _ h, Panel.set_ne _ h]
      exact .refl _
  obtain ⟨f, res, hits⟩ := (Panel.occurs_iff_of_agree g (t.set_tidy (Probe.prin_tidy hm))
    (t.set_tidy tidy) ag).mp occ
  have at_p := hits p
  rw [Panel.set_self] at at_p
  exact ⟨f, res, (Panel.tests_set_self b).mp hits.tests, test _ ((two f).generic p) at_p⟩

theorem assemblyStepRaise [Packets] [Theory] [Definite.Theory]
    [JLSS] [ProductTheory] [JLResult] [Pat.Counts] [Weighted] [FrobeniusDensity] :
    Raise where
  raise {p q ρ P s} hp g t b fire hs ht := by
    obtain ⟨S, a⟩ := shape t
    obtain ⟨D⟩ := Definite.Theory.nonempty a.odd
    obtain ⟨f, res, tests, sup⟩ := fire_super g t fire
    have trans : Nontrivial (D.transfer f) := by
      refine (JLResult.nontrivial D a.odd f).mpr fun r k => ?_
      have eq : (two f).loc r = f.loc r := Entry.mk_zero_loc ..
      rw [← eq]
      by_cases n : r = p
      · subst r; exact .inr sup
      obtain ⟨i, br⟩ := a.st n k
      have hit := tests r n
      rw [br, Probe.st_hits_iff] at hit
      obtain ⟨χ, st, -⟩ := hit
      exact .inl ⟨χ, st⟩
    obtain ⟨piece, pk⟩ := Piece.of_transfer a.odd trans
    obtain ⟨_, init⟩ := piece.ready a g hp b (a.sph hp b) pk res tests
    exact init.finish a g hp b hs ht

end Raising
end OAI.NumberTheory.Transcendence.Modularity
