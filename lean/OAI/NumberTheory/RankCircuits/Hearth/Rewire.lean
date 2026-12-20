module
-- OAI.NumberTheory.EllipticRank changes: Tight box transport via Binned recodings.
public import OAI.NumberTheory.RankCircuits.Tunnel.Printer
public import OAI.NumberTheory.RankCircuits.Hearth.Recycle
public import OAI.NumberTheory.RankCircuits.Hearth.Rebox
public import OAI.NumberTheory.RankCircuits.Harp.Sample
public import OAI.NumberTheory.RankCircuits.Harp.Reprise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

open Igneous NSA Harp Square Hearth

namespace Hearth

variable {E : EC.Env}

@[internal] def Boxed (p : HPerm (Actor E)) : Prop :=
  (∀ a, ifst (p a) = ifst a) ∧
  ∃ f : HPerm (Packet E), Binned f ∧ Sends f (letterbook E) (letterbook E) ∧
    ∀ a, seen (p a) = hitEar f (seen a)

theorem Keeps.route {g} (h : Keeps g) (E : EC.Env) :
    ∃ p : HPerm (Actor E), Boxed p ∧
    ∀ r v f a b,
      play (pluck (oneRow E r v) f) a b =
        play (pluck (oneRow E (g r) v) f) (p a) (p b) := by
  standardize with h
  have inj : Function.Injective g := fun {_ _} => h.1 _ _
  rename_i r
  let u : r.Route :=
    ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj), h.2.1⟩
  refine ⟨u.router _,⟨(fun _ => rfl), u.pile _, Rack.binned_pile u, ?_, ?_⟩, u.route_play⟩
  · intro x y
    exact (u.inbox _).injective.eq_iff
  · intro a
    exact congrArg (fun p => p.2) (u.observe_router a)

end Hearth

namespace Harp.Instrument
open Arena

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}
variable (D : Instrument E V) (S : V.Pt)

/-- Boxed actor permutations admit isometries preserving note costs
whenever the note matrices are conjugated (and offsets match);
and fixing the seed under box permutation. -/
def BoxTransport : Prop :=
  ∀ p : HPerm (Actor E), Hearth.Boxed p → ∃ i : V.Aut,
    i S = S ∧
    ∀ a b : Note E, offset a = offset b →
      (field E).pm p * play (noteLine a) = play (noteLine b) * (field E).pm p →
      ∀ X, D.note b (i X) = D.note a X

/-- Transport equation for row-note costs. -/
private structure Match (g : Row ⟶ᵢ Row) (i : V.Aut) : Prop where
  keeps : Keeps g
  note (r v a b) (ha : ifst a = oneRow E r v)
      (hb : ifst b = oneRow E (g r) v) (e : isnd a = isnd b) (X) :
      D.note b (i X) = D.note a X

variable {D S} {g : Row ⟶ᵢ Row} {i : V.Aut}

private theorem BoxTransport_match (h : D.BoxTransport S) (hg : Keeps g) :
    ∃ i : V.Aut, i S = S ∧ Match D g i := by
  obtain ⟨p,bp,e⟩ := hg.route E
  obtain ⟨i,is,n⟩ := h p bp
  refine ⟨i,is,hg,?_⟩
  intro r v a b ha hb eq
  apply n
  · standardize with eq; rw [eq]
  apply NF.pm_transport
  intro x y
  rw [noteLine,noteLine,ha,hb,eq]
  exact e ..

namespace Match

private theorem stem_route (h : Match D g i) (r t s X) :
    D.dense (stem E (g r) t s) (i X) = D.dense (stem E r t s) X := by
  have m (k : ℕˢ) (b) :
      D.note (probeNote (k • Stencil.rod E (g r) s) b) (i X) =
      D.note (probeNote (k • Stencil.rod E r s) b) X := by
    apply h.note r (k • Stencil.vec s)
    · rw [oneRow_nsmul]; standardize; rfl
    · rw [oneRow_nsmul]; standardize; rfl
    · standardize; rfl
  simp only [stem,Stencil.rate,Igneous.rowPrice,rowRate,h.keeps.level,h.keeps.bit,
    dense,band_chord_apply,partChord,band_pedal,Loss.smul_apply,band_dual,Loss.add_apply,m]

private theorem j_route (h : Match D g i) (r t X) :
    D.dense (j E (g r) t) (i X) = D.dense (j E r t) X := by
  have m := h.stem_route r t
  unfold dense at m
  simp only [j,bank,dense,band_scale,band_add,Loss.smul_apply,
    Loss.add_apply,band_sum_apply,m]

private theorem pen_route (h : Match D g i) (r X) :
    D.dense (pen E (g r)) (i X) = D.dense (pen E r) X := by
  have m (c l) : D.note (tiltNote (peg E (g r) c) l) (i X) =
      D.note (tiltNote (peg E r c) l) X := by
    simp only [← Stencil.axis_rod]
    apply h.note r (Stencil.vec (Stencil.axis c)) <;> standardize <;> rfl
  simp only [pen,dense,band_scale,Loss.smul_apply,band_sum_apply,band_atom,m]

private theorem cost_route (h : Match D g i) (d : Tag) (X) :
    D.cost (d.rename g) (i X) = D.cost d X := by
  have j := h.j_route
  have t := h.stem_route
  have p := h.pen_route
  unfold dense at j t p
  cases d using Tag.cases
  · simp [Loss.zero_apply]
  · simp only [Tag.rename_burn,cost,dense,Tag.score_burn,band_scale,Loss.smul_apply,
      Fuel.fire,band_total_apply,Fuel.total_rename,ign,band_add,Loss.add_apply,j,p]
  simp only [Tag.rename_pulse,cost,dense,Tag.score_pulse,flash,axial,
    band_scale,Loss.smul_apply,band_add,Loss.add_apply,t,j,p]

end Match

theorem BoxTransport.recyclable (h : D.BoxTransport S) : D.Recyclable S := by
  intro g hg
  obtain ⟨i,is,m⟩ := BoxTransport_match h hg
  refine ⟨i,hg,is,m.cost_route,?_⟩
  intro f X
  simp only [rate_apply,Fuel.total_rename,m.j_route]

end Harp.Instrument
end OAI.NumberTheory.RankCircuits
