// Made by Loia Labs LLC. Credit line only: no copyright claim is made in this file;
// licence terms are in the LICENSE of the record that carries it.
// The sums behind the captain's story. Every line is proved again by exact.js on the reader's device, and by tools/check.js here.
const PENCIL = [
  { id: 'island', t: 'Can you hit the island?', s: [
    ['Cocos Island’s peak is 0.576 km high, and Earth’s middle is 6,371 km down. Your line of sight just grazes the sea, so it makes a square corner there. Pythagoras gives its length, squared.', '(6371 + 0.576)^2 - 6371^2 = 7339.723776'],
    ['So the peak shows from between 85 and 86 km.', '85^2 < 7339.723776 < 86^2'],
    ['Your eye is 5 m above the water. That adds between 7 and 8 km.', '7^2 < (6371 + 0.005)^2 - 6371^2 < 8^2'],
    ['Call it 93 km in all. A sea mile is 1.852 km, so you see it from about 50 sea miles.', '50 < 93 / 1.852 < 51'],
    ['The island lies 1,055 sea miles north of Callao and 594 west. The straight line between is about 1,210.', '1210^2 < 1055^2 + 594^2 < 1211^2'],
    ['One degree off course is 1 mile sideways in every 57.3. You can afford 50 in 1,210, so a bit over two degrees each way.', '2 < 50 / 1210 * 57.3 < 3'],
    ['Make 5 sea miles an hour, day and night, and it takes about ten days.', '10 < 1210 / (5 * 24) < 11']],
    z: 'That’s clear weather, no current and a steady hand. Cocos sits in a very rainy sea, so a real captain had it harder.' },
  { id: 'madonna', t: 'What would the golden Madonna weigh?', s: [
    ['You just about float, so you weigh what your own shape weighs in water. Gold is 19.3 times as heavy. Somebody small, 5 feet and 100 pounds, in solid gold:', '19.3 * 100 = 1930'],
    ['At 7 feet she grows up, across and through, so 7/5 goes in three times.', '1930 * (7/5)^3 = 5295.92'],
    ['Print says 780 pounds. That’s between six and seven times too light.', '6 * 780 < 5295.92 < 7 * 780'],
    ['Hollow would do it. Skin grows two ways, so about 15 square feet becomes', '15 * (7/5)^2 = 29.4'],
    ['and 780 pounds of gold spread over that is about a quarter of an inch thick.', '0.26 < 780 / (19.3 * 62.4) / 29.4 * 12 < 0.27']],
    z: 'A crown, robes and a child only add gold, so 5,296 is the low end. A cubic foot of water weighs about 62.4 pounds.' }];
if (typeof module !== 'undefined') module.exports = PENCIL; else window.PENCIL = PENCIL;
